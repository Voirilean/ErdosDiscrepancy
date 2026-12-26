import Mathlib
import ErdosDiscrepancy.Specs.LogAveragedElliott
import SelbergSieve.Impl.GreenTao.ChenCount.TripleAmbient.PNT.Main

/-!
# Lemma 3.5: Hoeffding concentration of `F(x, Y_H)`

Lemma 3.5 of Tao, *The logarithmically averaged Chowla and Elliott conjectures for two-point
correlations* (`arXiv:1509.05422v4`), for `ε` smaller than an absolute constant.  Under the
Chinese remainder theorem `F(x, y) = ∑_{p ∈ P_H} F_p(x, y mod p)` is a sum of independent bounded
variables, and the prime number theorem gives `|P_H| ≤ 2 ε² H / log H`.
-/

noncomputable section

open scoped BigOperators Classical
open Filter Topology
open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Specs.LogAveragedElliott

namespace ErdosDiscrepancy.Impl.LogAveragedElliott


/-- Averaging a function of `y mod p` over `y mod N`. -/
theorem sum_comp_cast (N p : ℕ) [NeZero N] [NeZero p] (h : p ∣ N) (f : ZMod p → ℂ) :
    ∑ y : ZMod N, f (ZMod.castHom h (ZMod p) y) = ((N : ℂ) / p) * ∑ r, f r := by
  set φ := ZMod.castHom h (ZMod p) with hφ
  have hsurj : Function.Surjective φ := ZMod.ringHom_surjective φ
  set K := (Finset.univ.filter (fun y : ZMod N => φ y = 0)).card with hK
  have hfib : ∀ r : ZMod p, (Finset.univ.filter (fun y : ZMod N => φ y = r)).card = K := by
    intro r
    obtain ⟨y0, hy0⟩ := hsurj r
    refine Finset.card_bij' (fun y _ => y - y0) (fun y _ => y + y0) ?_ ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      rw [map_sub, hy, hy0, sub_self]
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      rw [map_add, hy, hy0, zero_add]
    · intro y _; simp
    · intro y _; simp
  have hsum : ∀ g : ZMod p → ℂ, ∑ y : ZMod N, g (φ y) = (K : ℂ) * ∑ r, g r := by
    intro g
    rw [← Finset.sum_fiberwise Finset.univ φ (fun y => g (φ y)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => g r) (fun y hy => by
      rw [(Finset.mem_filter.mp hy).2]), Finset.sum_const, hfib r, nsmul_eq_mul]
  have hN : (N : ℂ) = (K : ℂ) * p := by
    have := hsum (fun _ => 1)
    simpa [ZMod.card] using this
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  rw [hsum f, hN, mul_div_assoc, div_self hp, mul_one]

/-- Hoeffding's lemma for a mean zero function on a finite set. -/
theorem sum_exp_le {α : Type*} [Fintype α] (X : α → ℝ) (c l : ℝ) (hc : 0 < c)
    (hX : ∀ a, |X a| ≤ c) (hmean : ∑ a, X a = 0) :
    ∑ a, Real.exp (l * X a) ≤ (Fintype.card α : ℝ) * Real.exp (l ^ 2 * c ^ 2 / 2) := by
  have hpt : ∀ a, Real.exp (l * X a) ≤
      (Real.exp (-(l * c)) + Real.exp (l * c)) / 2 +
        X a * ((Real.exp (l * c) - Real.exp (-(l * c))) / (2 * c)) := by
    intro a
    have h := abs_le.mp (hX a)
    set w : ℝ := (X a + c) / (2 * c) with hw
    have hw0 : 0 ≤ w := div_nonneg (by linarith [h.1]) (by linarith)
    have hw1 : 0 ≤ 1 - w := by
      rw [sub_nonneg, hw, div_le_one (by linarith)]; linarith [h.2]
    have hconv := convexOn_exp.2 (Set.mem_univ (-(l * c))) (Set.mem_univ (l * c)) hw1 hw0
      (by ring)
    simp only [smul_eq_mul] at hconv
    have e : (1 - w) * -(l * c) + w * (l * c) = l * X a := by
      rw [hw]; field_simp; ring
    rw [e] at hconv
    refine hconv.trans_eq ?_
    rw [hw]; field_simp; ring
  refine (Finset.sum_le_sum fun a _ => hpt a).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.sum_mul, hmean, zero_mul, add_zero,
    Finset.card_univ, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have h := Real.cosh_le_exp_half_sq (l * c)
  rw [Real.cosh_eq, add_comm, mul_pow] at h
  exact h

/-- One-sided Hoeffding inequality on a product of finite sets. -/
theorem card_tail_le {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : ι → Type*}
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] (X : (i : ι) → κ i → ℝ) (c s : ℝ)
    (hc : 0 < c) (hs : 0 ≤ s) (hn : 0 < Fintype.card ι)
    (hX : ∀ i a, |X i a| ≤ c) (hmean : ∀ i, ∑ a, X i a = 0) :
    ((Finset.univ.filter (fun w : (i : ι) → κ i => s ≤ ∑ i, X i (w i))).card : ℝ) ≤
      (Fintype.card ((i : ι) → κ i) : ℝ) *
        Real.exp (-(s ^ 2 / (2 * (Fintype.card ι : ℝ) * c ^ 2))) := by
  set n : ℝ := (Fintype.card ι : ℝ) with hndef
  have hn0 : 0 < n := by rw [hndef]; exact_mod_cast hn
  set l : ℝ := s / (n * c ^ 2) with hl
  have hl0 : 0 ≤ l := div_nonneg hs (by positivity)
  have h1 : ((Finset.univ.filter (fun w : (i : ι) → κ i => s ≤ ∑ i, X i (w i))).card : ℝ) *
      Real.exp (l * s) ≤ ∑ w : (i : ι) → κ i, Real.exp (l * ∑ i, X i (w i)) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine le_trans (Finset.sum_le_sum fun w hw => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => (Real.exp_pos _).le))
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hw).2 hl0)
  have h2 : ∑ w : (i : ι) → κ i, Real.exp (l * ∑ i, X i (w i)) =
      ∏ i, ∑ a, Real.exp (l * X i a) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.mul_sum, Real.exp_sum]
  have h3 : ∏ i, ∑ a, Real.exp (l * X i a) ≤
      ∏ i : ι, (Fintype.card (κ i) : ℝ) * Real.exp (l ^ 2 * c ^ 2 / 2) :=
    Finset.prod_le_prod (fun i _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
      (fun i _ => sum_exp_le (X i) c l hc (hX i) (hmean i))
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    ← Real.exp_nat_mul] at h3
  have hcard : (Fintype.card ((i : ι) → κ i) : ℝ) = ∏ i : ι, (Fintype.card (κ i) : ℝ) := by
    rw [Fintype.card_pi, Nat.cast_prod]
  rw [← hcard, ← hndef] at h3
  have h4 := h1.trans (h2.le.trans h3)
  have h5 : Real.exp (n * (l ^ 2 * c ^ 2 / 2)) =
      Real.exp (-(s ^ 2 / (2 * n * c ^ 2))) * Real.exp (l * s) := by
    rw [← Real.exp_add]
    congr 1
    rw [hl]; field_simp; ring
  rw [h5, ← mul_assoc] at h4
  exact le_of_mul_le_mul_right h4 (Real.exp_pos _)

theorem norm_roundLattice_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖roundLattice ε z‖ ≤ 3 := by
  have he2 : 0 < ε ^ 2 := by positivity
  have he21 : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε1
  have key : ∀ u : ℝ, |u| ≤ 1 → |((⌊u / ε ^ 2 + 1 / 2⌋ : ℤ) : ℝ) * ε ^ 2| ≤ 3 / 2 := by
    intro u hu
    have h1 := Int.floor_le (u / ε ^ 2 + 1 / 2)
    have h2 := Int.lt_floor_add_one (u / ε ^ 2 + 1 / 2)
    have h3 := mul_le_mul_of_nonneg_right h1 he2.le
    have h4 := mul_lt_mul_of_pos_right h2 he2
    have e : (u / ε ^ 2 + 1 / 2) * ε ^ 2 = u + ε ^ 2 / 2 := by field_simp; ring
    rw [e] at h3 h4
    rw [add_mul, one_mul] at h4
    have hu' := abs_le.mp hu
    rw [abs_le]
    constructor <;> linarith [hu'.1, hu'.2]
  have hre : |z.re| ≤ 1 := by rw [← hz]; exact Complex.abs_re_le_abs z
  have him : |z.im| ≤ 1 := by rw [← hz]; exact Complex.abs_im_le_abs z
  have e : roundLattice ε z = (((((⌊z.re / ε ^ 2 + 1 / 2⌋ : ℤ) : ℝ) * ε ^ 2 : ℝ)) : ℂ) +
      (((((⌊z.im / ε ^ 2 + 1 / 2⌋ : ℤ) : ℝ) * ε ^ 2 : ℝ)) : ℂ) * Complex.I := by
    unfold roundLattice; push_cast; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  linarith [key z.re hre, key z.im him]

theorem card_residue_le (H m : ℕ) (hm : 0 < m) (c : ℤ) :
    ((Finset.Icc 1 H).filter (fun j : ℕ => (m : ℤ) ∣ (j : ℤ) - c)).card ≤ H / m + 1 := by
  rw [← Finset.card_range (H / m + 1)]
  refine Finset.card_le_card_of_injOn (fun j => j / m) ?_ ?_
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hj
    simp only [Finset.mem_coe, Finset.mem_range]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hj.1.2)
  · intro j hj k hk hjk
    simp only [Finset.mem_coe, Finset.mem_filter] at hj hk
    have h : (m : ℤ) ∣ (k : ℤ) - (j : ℤ) := by
      have := dvd_sub hk.2 hj.2
      simpa using this
    have h' : j % m = k % m := Nat.modEq_iff_dvd.mpr h
    have hjk' : j / m = k / m := hjk
    rw [← Nat.div_add_mod j m, ← Nat.div_add_mod k m, hjk', h']

theorem card_primesPH_le (ε : ℝ) (hε : 0 < ε) :
    ∃ H₁ : ℝ, ∀ H : ℕ, H₁ ≤ (H : ℝ) → 1 < Real.log H →
      ((primesPH ε H).card : ℝ) ≤ 2 * ε ^ 2 * H / Real.log H := by
  have he2 : 0 < ε ^ 2 := by positivity
  have h := Selberg.prime_number_theorem.eventually_le_const (u := 3 / 2) (by norm_num)
  obtain ⟨X, hX⟩ := eventually_atTop.mp h
  refine ⟨max (max (X / ε ^ 2) (2 / ε ^ 2)) (Real.exp (1 - 8 * Real.log ε)), fun H hH hlog => ?_⟩
  have h1 : X / ε ^ 2 ≤ (H : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hH
  have h2 : 2 / ε ^ 2 ≤ (H : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hH
  have h3 : Real.exp (1 - 8 * Real.log ε) ≤ (H : ℝ) := le_trans (le_max_right _ _) hH
  set x : ℝ := ε ^ 2 * H with hx
  have hxX : X ≤ x := by
    rw [hx, mul_comm]; exact (div_le_iff₀ he2).mp h1
  have hx2 : 2 ≤ x := by
    rw [hx, mul_comm]; exact (div_le_iff₀ he2).mp h2
  have hHpos : (0 : ℝ) < H := lt_of_lt_of_le (Real.exp_pos _) h3
  have hlogH : 1 - 8 * Real.log ε ≤ Real.log H := by
    have := Real.log_le_log (Real.exp_pos _) h3
    rwa [Real.log_exp] at this
  have hlogx : 3 / 4 * Real.log H ≤ Real.log x := by
    rw [hx, Real.log_mul he2.ne' hHpos.ne', Real.log_pow]
    push_cast
    linarith
  have hlx : 0 < Real.log x := by linarith
  have hb := hX x hxX
  have hcard : ((primesPH ε H).card : ℝ) ≤
      (((Finset.Iic ⌊x⌋₊).filter Nat.Prime).card : ℝ) := by
    refine Nat.cast_le.mpr (Finset.card_le_card fun p hp => ?_)
    unfold primesPH at hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    rw [Finset.mem_filter, Finset.mem_Iic]
    exact ⟨hp.1.2, hp.2⟩
  refine hcard.trans ?_
  have hx0 : 0 < x := by linarith
  rw [div_le_iff₀ hx0] at hb
  have hb' : (((Finset.Iic ⌊x⌋₊).filter Nat.Prime).card : ℝ) * (3 / 4 * Real.log H) ≤
      3 / 2 * x :=
    le_trans (mul_le_mul_of_nonneg_left hlogx (Nat.cast_nonneg _)) hb
  rw [le_div_iff₀ (by linarith)]
  have e : 2 * ε ^ 2 * (H : ℝ) = 2 * x := by rw [hx]; ring
  rw [e]
  linarith

set_option maxHeartbeats 800000 in
theorem hoeffding_small :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (a : ℕ) (b h : ℤ) (ε : ℝ), 1 ≤ a → h ≠ 0 → 0 < ε → ε ≤ ε₀ →
      ∃ H₀ : ℝ, 1 ≤ H₀ ∧
        ∀ (H : ℕ), H₀ ≤ (H : ℝ) → a ∣ H →
        ∀ (g₁ g₂ : ℕ → ℂ),
          (∀ n : ℕ, 1 ≤ n → ‖g₁ n‖ = 1) → (∀ n : ℕ, 1 ≤ n → ‖g₂ n‖ = 1) →
          ∀ x : (ℕ → ℂ) × (ℕ → ℂ), (∃ n : ℕ, x = XH a ε H g₁ g₂ n) →
            ((HoeffdingSet a b h ε H g₁ g₂ x).card : ℝ) ≤
              Real.exp (-(ε ^ 7 * (H : ℝ) / Real.log (H : ℝ))) * (PHprod ε H : ℝ) := by
  refine ⟨1 / 100000, by norm_num, fun a b h ε ha _ hε hε₀ => ?_⟩
  have hε1 : ε ≤ 1 := hε₀.trans (by norm_num)
  have he2 : 0 < ε ^ 2 := by positivity
  have he21 : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε1
  obtain ⟨H₁, hH₁⟩ := card_primesPH_le ε hε
  refine ⟨max (max (max 9 H₁) (16 / ε ^ 14)) (2 / ε ^ 2), ?_,
    fun H hH _ g₁ g₂ hg₁ hg₂ x hx => ?_⟩
  · exact le_trans (by norm_num : (1 : ℝ) ≤ 9)
      (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _))
  have hH9 : (9 : ℝ) ≤ H := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_max_left _ _)) hH
  have hHH₁ : H₁ ≤ (H : ℝ) := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_max_left _ _)) hH
  have hH16 : 16 / ε ^ 14 ≤ (H : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hH
  have hH2 : 2 / ε ^ 2 ≤ (H : ℝ) := le_trans (le_max_right _ _) hH
  have hHpos : (0 : ℝ) < H := by linarith
  have hlogH : 1 < Real.log H := by
    rw [Real.lt_log_iff_exp_lt hHpos]
    exact lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) hH9
  set L : ℝ := (H : ℝ) / Real.log H with hL
  have hLpos : 0 < L := div_pos hHpos (by linarith)
  have hL7 : 2 ≤ ε ^ 7 * L := by
    have hsq : Real.sqrt H * Real.sqrt H = H := Real.mul_self_sqrt hHpos.le
    have hs0 : 0 < Real.sqrt H := Real.sqrt_pos.mpr hHpos
    have hlog : Real.log H ≤ 2 * Real.sqrt H := by
      have h1 := Real.log_le_sub_one_of_pos hs0
      rw [Real.log_sqrt hHpos.le] at h1
      linarith
    have h4 : 4 / ε ^ 7 ≤ Real.sqrt H := by
      rw [Real.le_sqrt (by positivity) hHpos.le, div_pow]
      have e : (4 : ℝ) ^ 2 / (ε ^ 7) ^ 2 = 16 / ε ^ 14 := by ring
      rw [e]; exact hH16
    rw [div_le_iff₀ (by positivity)] at h4
    have h5 : Real.sqrt H / 2 ≤ L := by
      rw [hL, le_div_iff₀ (by linarith)]
      have := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ Real.sqrt H / 2 by positivity)
      nlinarith
    have h6 := mul_le_mul_of_nonneg_left h5 (show (0 : ℝ) ≤ ε ^ 7 by positivity)
    linarith
  set P := primesPH ε H with hPdef
  have hPmem : ∀ p ∈ P, p.Prime ∧ ε ^ 2 * (H : ℝ) / 2 ≤ p := by
    intro p hp
    rw [hPdef] at hp
    unfold primesPH at hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    exact ⟨hp.2, Nat.ceil_le.mp hp.1.1⟩
  have hPcard : (P.card : ℝ) ≤ 2 * ε ^ 2 * L := by
    have := hH₁ H hHH₁ hlogH
    rw [← hPdef] at this
    refine this.trans_eq ?_
    rw [hL]; ring
  obtain ⟨n0, hn0⟩ := hx
  have hx1 : ∀ j : ℕ, 1 ≤ j → ‖x.1 j‖ ≤ 3 := by
    intro j hj
    rw [hn0]
    simp only [XH]
    split_ifs
    · exact norm_roundLattice_le hε hε1 (hg₁ _ (by omega))
    · simp
  have hx2 : ∀ j : ℕ, 1 ≤ j → ‖x.2 j‖ ≤ 3 := by
    intro j hj
    rw [hn0]
    simp only [XH]
    split_ifs
    · exact norm_roundLattice_le hε hε1 (hg₂ _ (by omega))
    · simp
  -- the local factors
  set G : (p : ℕ) → ZMod p → ℂ := fun p r =>
    starRingEnd ℂ (g₁ p * g₂ p) * ∑ j ∈ Finset.Icc 1 H,
      if (1 ≤ (j : ℤ) + (p : ℤ) * h ∧ (j : ℤ) + (p : ℤ) * h ≤ (H : ℤ)) ∧
          Int.ModEq ((a : ℤ) * (p : ℤ)) ((a : ℤ) * ((r.val : ℕ) : ℤ) + (j : ℤ)) ((p : ℤ) * b)
      then x.1 j * x.2 (((j : ℤ) + (p : ℤ) * h).toNat)
      else 0 with hG
  have hF : ∀ y : ZMod (PHprod ε H),
      Fval a b h ε H g₁ g₂ x y = ∑ p ∈ P, G p (y.val : ZMod p) := by
    intro y
    unfold Fval
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [hG]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : Int.ModEq ((a : ℤ) * (p : ℤ))
        ((a : ℤ) * ((((y.val : ℕ) : ZMod p).val : ℕ) : ℤ) + (j : ℤ))
        ((a : ℤ) * ((y.val : ℕ) : ℤ) + (j : ℤ)) := by
      rw [ZMod.val_natCast, Int.natCast_mod]
      exact (Int.ModEq.mul_left' (Int.mod_modEq _ _)).add_right _
    have h2 : Int.ModEq ((a : ℤ) * (p : ℤ)) ((a : ℤ) * ((y.val : ℕ) : ℤ) + (j : ℤ)) ((p : ℤ) * b) ↔
        Int.ModEq ((a : ℤ) * (p : ℤ))
          ((a : ℤ) * ((((y.val : ℕ) : ZMod p).val : ℕ) : ℤ) + (j : ℤ)) ((p : ℤ) * b) :=
      ⟨fun e => h1.trans e, fun e => h1.symm.trans e⟩
    simp only [h2]
  set B : ℝ := 27 / ε ^ 2 with hB
  have hBpos : 0 < B := by positivity
  have hGb : ∀ p ∈ P, ∀ r : ZMod p, ‖G p r‖ ≤ B := by
    intro p hp r
    have hpp := hPmem p hp
    have hp0 : 0 < p := hpp.1.pos
    have hap : 0 < a * p := Nat.mul_pos (by omega) hp0
    have hc : ‖starRingEnd ℂ (g₁ p * g₂ p)‖ = 1 := by
      rw [RCLike.norm_conj, norm_mul, hg₁ p hpp.1.one_le, hg₂ p hpp.1.one_le, one_mul]
    set T := (Finset.Icc 1 H).filter
      (fun j : ℕ => ((a * p : ℕ) : ℤ) ∣ (j : ℤ) - ((p : ℤ) * b - (a : ℤ) * (r.val : ℤ))) with hT
    have h1 : ‖∑ j ∈ Finset.Icc 1 H,
        if (1 ≤ (j : ℤ) + (p : ℤ) * h ∧ (j : ℤ) + (p : ℤ) * h ≤ (H : ℤ)) ∧
          Int.ModEq ((a : ℤ) * (p : ℤ)) ((a : ℤ) * ((r.val : ℕ) : ℤ) + (j : ℤ)) ((p : ℤ) * b)
        then x.1 j * x.2 (((j : ℤ) + (p : ℤ) * h).toNat) else 0‖ ≤ 9 * T.card := by
      refine (norm_sum_le _ _).trans ?_
      have h2 : ∀ j ∈ Finset.Icc 1 H, ‖if (1 ≤ (j : ℤ) + (p : ℤ) * h ∧
          (j : ℤ) + (p : ℤ) * h ≤ (H : ℤ)) ∧
          Int.ModEq ((a : ℤ) * (p : ℤ)) ((a : ℤ) * ((r.val : ℕ) : ℤ) + (j : ℤ)) ((p : ℤ) * b)
          then x.1 j * x.2 (((j : ℤ) + (p : ℤ) * h).toNat) else 0‖ ≤
          (if j ∈ T then (9 : ℝ) else 0) := by
        intro j hj
        by_cases hcond : (1 ≤ (j : ℤ) + (p : ℤ) * h ∧ (j : ℤ) + (p : ℤ) * h ≤ (H : ℤ)) ∧
            Int.ModEq ((a : ℤ) * (p : ℤ)) ((a : ℤ) * ((r.val : ℕ) : ℤ) + (j : ℤ)) ((p : ℤ) * b)
        · have hjT : j ∈ T := by
            rw [hT, Finset.mem_filter]
            refine ⟨hj, ?_⟩
            have h3 := Int.modEq_iff_dvd.mp hcond.2
            have e : (j : ℤ) - ((p : ℤ) * b - (a : ℤ) * (r.val : ℤ)) =
                -((p : ℤ) * b - ((a : ℤ) * ((r.val : ℕ) : ℤ) + (j : ℤ))) := by ring
            rw [e, Nat.cast_mul]
            exact dvd_neg.mpr h3
          rw [if_pos hcond, if_pos hjT, norm_mul]
          have hj1 := (Finset.mem_Icc.mp hj).1
          have hk : 1 ≤ (((j : ℤ) + (p : ℤ) * h).toNat) := by
            have := hcond.1.1
            omega
          have := mul_le_mul (hx1 j hj1) (hx2 _ hk) (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 3)
          linarith
        · rw [if_neg hcond, norm_zero]
          split_ifs <;> norm_num
      refine (Finset.sum_le_sum h2).trans ?_
      rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)) (by norm_num)
    have h3 : (T.card : ℝ) ≤ 3 / ε ^ 2 := by
      have h4 : T.card ≤ H / (a * p) + 1 := by rw [hT]; exact card_residue_le H (a * p) hap _
      have h5 : ((H / (a * p) : ℕ) : ℝ) ≤ 2 / ε ^ 2 := by
        refine (Nat.cast_le.mpr (Nat.div_le_div_left (Nat.le_mul_of_pos_left p (by omega))
          hp0)).trans (Nat.cast_div_le.trans ?_)
        rw [div_le_div_iff₀ (by exact_mod_cast hp0) he2]
        have := hpp.2
        linarith
      have h6 : (1 : ℝ) ≤ 1 / ε ^ 2 := by rw [le_div_iff₀ he2]; linarith
      have h7 : (T.card : ℝ) ≤ ((H / (a * p) : ℕ) : ℝ) + 1 := by exact_mod_cast h4
      have e : (3 : ℝ) / ε ^ 2 = 2 / ε ^ 2 + 1 / ε ^ 2 := by ring
      linarith
    simp only [hG]
    rw [norm_mul, hc, one_mul]
    refine h1.trans ((mul_le_mul_of_nonneg_left h3 (by norm_num)).trans_eq ?_)
    rw [hB]; ring
  -- centred local factors
  set μ : (p : ℕ) → ℂ := fun p => if hp : p = 0 then 0 else
    haveI : NeZero p := ⟨hp⟩
    (∑ r : ZMod p, G p r) / p with hμ
  have hdvd : ∀ p ∈ P, p ∣ PHprod ε H := fun p hp => by
    rw [hPdef] at hp; exact Finset.dvd_prod_of_mem _ hp
  have hPH0 : (PHprod ε H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (PHprod_pos ε H).ne'
  have hmean : FvalMean a b h ε H g₁ g₂ x = ∑ p ∈ P, μ p := by
    have h1 : ∀ p ∈ P, ∑ y : ZMod (PHprod ε H), G p (y.val : ZMod p) =
        (PHprod ε H : ℂ) * μ p := by
      intro p hp
      have hp0 : p ≠ 0 := (hPmem p hp).1.ne_zero
      haveI : NeZero p := ⟨hp0⟩
      have h2 : ∀ y : ZMod (PHprod ε H), (y.val : ZMod p) =
          ZMod.castHom (hdvd p hp) (ZMod p) y := by
        intro y
        rw [ZMod.castHom_apply, ZMod.natCast_val]
      simp only [h2]
      rw [sum_comp_cast (PHprod ε H) p (hdvd p hp) (G p)]
      simp only [hμ, dif_neg hp0]
      ring
    unfold FvalMean
    simp only [hF]
    rw [Finset.sum_comm, Finset.sum_congr rfl h1, ← Finset.mul_sum, mul_div_cancel_left₀ _ hPH0]
  -- transfer to the product
  set e1 : ZMod (PHprod ε H) ≃+* ZMod (∏ i : P, (i : ℕ)) :=
    ZMod.ringEquivCongr (by rw [Finset.prod_coe_sort P (fun p => p), hPdef]; rfl) with he1
  have hcop : Pairwise (Function.onFun Nat.Coprime (fun i : P => (i : ℕ))) := by
    intro i j hij
    exact (Nat.coprime_primes (hPmem i i.2).1 (hPmem j j.2).1).mpr
      (fun h => hij (Subtype.ext h))
  set e : ZMod (PHprod ε H) ≃+* ((i : P) → ZMod (i : ℕ)) :=
    e1.trans (ZMod.prodEquivPi (fun i : P => (i : ℕ)) hcop) with he
  haveI hne : ∀ i : P, NeZero (i : ℕ) := fun i => ⟨(hPmem i i.2).1.ne_zero⟩
  have hey : ∀ (y : ZMod (PHprod ε H)) (i : P), (y.val : ZMod (i : ℕ)) = e y i := by
    intro y i
    have h : ZMod.castHom (hdvd i i.2) (ZMod (i : ℕ)) =
        (Pi.evalRingHom (fun i : P => ZMod (i : ℕ)) i).comp e.toRingHom := RingHom.ext_zmod _ _
    have := DFunLike.congr_fun h y
    rw [ZMod.castHom_apply, ← ZMod.natCast_val] at this
    exact this
  set t : ℝ := ε ^ 2 * L with ht
  have htpos : 0 < t := by positivity
  have htH : ε ^ 2 * (H : ℝ) / Real.log (H : ℝ) = t := by rw [ht, hL]; ring
  set X : (i : P) → ZMod (i : ℕ) → ℂ := fun i r => G i r - μ i with hX
  have hdiff : ∀ y : ZMod (PHprod ε H),
      Fval a b h ε H g₁ g₂ x y - FvalMean a b h ε H g₁ g₂ x = ∑ i : P, X i (e y i) := by
    intro y
    rw [hF, hmean, ← Finset.sum_sub_distrib, ← Finset.sum_coe_sort P
      (fun p => G p (y.val : ZMod p) - μ p)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hX, ← hey]
  have hμi : ∀ i : P, μ i = (∑ r : ZMod (i : ℕ), G i r) / (i : ℕ) := by
    intro i
    simp only [hμ, dif_neg (hPmem i i.2).1.ne_zero]
  have hXmean : ∀ i : P, ∑ r : ZMod (i : ℕ), X i r = 0 := by
    intro i
    have hi : ((i : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hPmem i i.2).1.ne_zero
    simp only [hX]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
      hμi, mul_div_cancel₀ _ hi, sub_self]
  have hXb : ∀ (i : P) (r : ZMod (i : ℕ)), ‖X i r‖ ≤ 2 * B := by
    intro i r
    have hi : (0 : ℝ) < (i : ℕ) := Nat.cast_pos.mpr (hPmem i i.2).1.pos
    have hm : ‖μ i‖ ≤ B := by
      rw [hμi, norm_div, Complex.norm_natCast, div_le_iff₀ hi]
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum fun r _ => hGb i i.2 r).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_comm]
    simp only [hX]
    refine (norm_sub_le _ _).trans ?_
    linarith [hGb i i.2 r]
  unfold HoeffdingSet
  rw [htH]
  simp only [hdiff]
  by_cases hn : Fintype.card P = 0
  · have hemp : IsEmpty P := Fintype.card_eq_zero_iff.mp hn
    rw [Finset.filter_false_of_mem, Finset.card_empty, Nat.cast_zero]
    · positivity
    · intro y _
      rw [Finset.univ_eq_empty, Finset.sum_empty, norm_zero]
      exact not_le.mpr htpos
  have hnpos : 0 < Fintype.card P := Nat.pos_of_ne_zero hn
  set W : ((i : P) → ZMod (i : ℕ)) → ℂ := fun w => ∑ i : P, X i (w i) with hW
  have htrans : (Finset.univ.filter (fun y : ZMod (PHprod ε H) =>
      t ≤ ‖∑ i : P, X i (e y i)‖)).card =
      (Finset.univ.filter (fun w => t ≤ ‖W w‖)).card := by
    refine Finset.card_equiv e.toEquiv (fun y => ?_)
    simp [hW]
  rw [htrans]
  have hcardW : (Fintype.card ((i : P) → ZMod (i : ℕ)) : ℝ) = (PHprod ε H : ℝ) := by
    rw [← Fintype.card_congr e.toEquiv, ZMod.card]
  set δ : ℝ := Real.exp (-((t / 2) ^ 2 / (2 * (Fintype.card P : ℝ) * (2 * B) ^ 2))) with hδ
  have hside : ∀ f : ℂ → ℝ, (∀ z, |f z| ≤ ‖z‖) → (∀ z w, f (z + w) = f z + f w) →
      f 0 = 0 →
      ((Finset.univ.filter (fun w => t / 2 ≤ f (W w))).card : ℝ) ≤ (PHprod ε H : ℝ) * δ := by
    intro f hf hadd hzero
    have hsum : ∀ {ι : Type} (s : Finset ι) (g : ι → ℂ), f (∑ i ∈ s, g i) = ∑ i ∈ s, f (g i) := by
      intro ι s g
      exact map_sum (AddMonoidHom.mk ⟨f, hzero⟩ hadd) g s
    have h1 := card_tail_le (κ := fun i : P => ZMod (i : ℕ)) (fun i r => f (X i r)) (2 * B)
      (t / 2) (by positivity) (by positivity) hnpos
      (fun i r => (hf _).trans (hXb i r))
      (fun i => by
        show ∑ r : ZMod (i : ℕ), f (X i r) = 0
        rw [← hsum, hXmean i, hzero])
    rw [hcardW, ← hδ] at h1
    simpa only [hW, hsum] using h1
  have hre := hside (fun z => z.re) Complex.abs_re_le_abs Complex.add_re Complex.zero_re
  have hre' := hside (fun z => -z.re) (fun z => by rw [abs_neg]; exact Complex.abs_re_le_abs z)
    (fun z w => by simp only [Complex.add_re]; ring) (by simp)
  have him := hside (fun z => z.im) Complex.abs_im_le_abs Complex.add_im Complex.zero_im
  have him' := hside (fun z => -z.im) (fun z => by rw [abs_neg]; exact Complex.abs_im_le_abs z)
    (fun z w => by simp only [Complex.add_im]; ring) (by simp)
  have hunion : (Finset.univ.filter (fun w => t ≤ ‖W w‖)) ⊆
      (Finset.univ.filter (fun w => t / 2 ≤ (W w).re)) ∪
      (Finset.univ.filter (fun w => t / 2 ≤ -(W w).re)) ∪
      (Finset.univ.filter (fun w => t / 2 ≤ (W w).im)) ∪
      (Finset.univ.filter (fun w => t / 2 ≤ -(W w).im)) := by
    intro w hw
    have h1 := (Finset.mem_filter.mp hw).2.trans (Complex.abs_le_abs_re_add_abs_im (W w))
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hcon
    simp only [not_or, not_le] at hcon
    obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := hcon
    have e1 : |(W w).re| < t / 2 := abs_lt.mpr ⟨by linarith, c1⟩
    have e2 : |(W w).im| < t / 2 := abs_lt.mpr ⟨by linarith, c3⟩
    linarith
  have hcard4 : ((Finset.univ.filter (fun w => t ≤ ‖W w‖)).card : ℝ) ≤
      4 * ((PHprod ε H : ℝ) * δ) := by
    have h1 := Finset.card_le_card hunion
    have h2 := h1.trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _))
    have h3 := Nat.cast_le (α := ℝ) |>.mpr h2
    push_cast at h3
    linarith
  refine hcard4.trans ?_
  have hexp : 2 * (ε ^ 7 * L) ≤ (t / 2) ^ 2 / (2 * (Fintype.card P : ℝ) * (2 * B) ^ 2) := by
    have hn' : (0 : ℝ) < Fintype.card P := by exact_mod_cast hnpos
    have hnP : (Fintype.card P : ℝ) ≤ 2 * ε ^ 2 * L := by
      rw [Fintype.card_coe]; exact hPcard
    rw [le_div_iff₀ (by positivity)]
    have e : (2 * B) ^ 2 = 2916 / ε ^ 4 := by rw [hB]; field_simp; ring
    have e2 : 2 * (ε ^ 7 * L) * (2 * (Fintype.card P : ℝ) * (2 * B) ^ 2) =
        (11664 * ε ^ 3 * L) * (Fintype.card P : ℝ) := by
      rw [e]; field_simp; ring
    rw [e2]
    have h1 := mul_le_mul_of_nonneg_left hnP (show (0 : ℝ) ≤ 11664 * ε ^ 3 * L by positivity)
    refine h1.trans ?_
    have h2 : 93312 * ε ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hε₀ (show (0 : ℝ) ≤ 93312 by norm_num)
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ ε ^ 4 * L ^ 2 / 4 by positivity)
    rw [ht]
    nlinarith [h3]
  have hδle : δ ≤ Real.exp (-(2 * (ε ^ 7 * L))) := by
    rw [hδ]; exact Real.exp_le_exp.mpr (by linarith)
  have h4 : (4 : ℝ) ≤ Real.exp (ε ^ 7 * L) := by
    have h5 := Real.add_one_le_exp (1 : ℝ)
    have h6 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have h7 := Real.exp_le_exp.mpr hL7
    nlinarith [Real.exp_pos (1 : ℝ)]
  have h8 : ε ^ 7 * (H : ℝ) / Real.log (H : ℝ) = ε ^ 7 * L := by rw [hL]; ring
  rw [h8]
  have h9 : 4 * δ ≤ Real.exp (-(ε ^ 7 * L)) := by
    refine (mul_le_mul h4 hδle (Real.exp_pos _).le (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]; congr 1; ring
  have h10 := mul_le_mul_of_nonneg_right h9 (Nat.cast_nonneg (α := ℝ) (PHprod ε H))
  linarith

/-- **Lemma 3.5** (Hoeffding inequality). -/
theorem hoeffding : HoeffdingStatement := hoeffding_small

end ErdosDiscrepancy.Impl.LogAveragedElliott
