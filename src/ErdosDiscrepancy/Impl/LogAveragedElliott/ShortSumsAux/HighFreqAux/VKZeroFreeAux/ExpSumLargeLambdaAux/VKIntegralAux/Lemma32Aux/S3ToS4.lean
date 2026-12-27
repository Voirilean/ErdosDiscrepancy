import Mathlib
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.VKIntegralAux.Lemma32Aux.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.VKIntegralAux.Lemma32Aux.DiscreteFourier
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.VKIntegralAux.Lemma32Aux.NewtonFibre

/-!
# Ford Lemma 3.2, step 3 (`S_3(p) ≤ d! p^{2s-d} max_c S_4(c,p)`)

Complete proof of `VKS3ToS4Statement` (card `FIX_M02D6C2A1CAE_S34C`), following
`docs/shared/notes/M02D6C2A1CAE/S3ToS4-proofplan.md` and its addendum.

Contents:

* the discrete character toolkit (`vkChar`, `vkVecChar`, orthogonality
  `sum_vkVecChar_eq`, multiplicativity `vkVecChar_sum_finset`);
* the vectors `vk34V`, `vk34U`, `vk34W`, the nonsingular `z`-locus `vk34TZ` and the
  residue vector `vk34ρ` (coordinates `x_i + 1`, as in `VKCountKCond`);
* `vk34_same_fibre` (fibre rigidity: `d ≤ k`, `1 ≤ q`, `VKPolyType k d T Ψ`);
* the master identity `vk34_master` in complex and real form `vk34_master_real`;
* the residue-class factorisation `vk34_sum_fibre_map`, `vk34_g_Xc`, `vk34_g_single`;
* the bridge `vk34_card_S3` (`S_3(p) = #{t : Quad True // W t = 0}`);
* the fibre decomposition `vk34_card_fibre_decomp`;
* the residue-class bijection `vk34S4Equiv` and the collapse `vk34_card_single`
  identifying the fibre `{b}` count with `VKS4Count k s d P Q Ψ q p c` for
  `b = -(c : ZMod p)`, `c < p`;
* the Cauchy–Schwarz + AM–GM bounds `vk34_fibre_bound`, `vk34_sum_g_bound`;
* the final assembly `vk_lemma32_s3_to_s4`.

The file imports only Mathlib and the three `Lemma32Aux` modules (`Defs`,
`DiscreteFourier`, `NewtonFibre`); `Targets.*` is never imported.
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

noncomputable section

open scoped BigOperators
open Classical
attribute [local instance] Classical.propDecidable

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-! ### Character orthogonality helpers (discrete Fourier on `(Fin k → ZMod M)`) -/
private def vkChar (M : ℕ) (a : ZMod M) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℝ) / (M : ℝ)))

private lemma vkChar_zero (M : ℕ) : vkChar M 0 = 1 := by
  simp [vkChar]

private lemma vkChar_norm (M : ℕ) (a : ZMod M) : ‖vkChar M a‖ = 1 := by
  unfold vkChar
  have h : (2 * Real.pi * Complex.I * ((a.val : ℝ) / (M : ℝ))) =
      (((2 * Real.pi * ((a.val : ℝ) / (M : ℝ))) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma vkChar_add (M : ℕ) [NeZero M] (a b : ZMod M) :
    vkChar M (a + b) = vkChar M a * vkChar M b := by
  unfold vkChar
  rw [← Complex.exp_add]
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hmod : (a + b).val = (a.val + b.val) % M := ZMod.val_add a b
  have hdiv : (a.val + b.val) = M * ((a.val + b.val) / M) + (a.val + b.val) % M :=
    (Nat.div_add_mod _ _).symm
  set q : ℕ := (a.val + b.val) / M
  have hreal : ((a + b).val : ℝ) / (M : ℝ) =
      ((a.val : ℝ) / (M : ℝ) + (b.val : ℝ) / (M : ℝ)) - (q : ℝ) := by
    rw [hmod, ← add_div, eq_sub_iff_add_eq]
    have hdivR : (a.val : ℝ) + (b.val : ℝ) =
        (M : ℝ) * (q : ℝ) + (((a.val + b.val) % M : ℕ) : ℝ) := by
      exact_mod_cast hdiv
    rw [div_add' _ _ _ hM, div_eq_div_iff hM hM]
    rw [hdivR]; ring
  have hrealC : (((a + b).val : ℝ) : ℂ) / ((M : ℝ) : ℂ) =
      (((a.val : ℝ) : ℂ) / ((M : ℝ) : ℂ) + ((b.val : ℝ) : ℂ) / ((M : ℝ) : ℂ)) - (q : ℂ) := by
    exact_mod_cast hreal
  have hexp :
      2 * Real.pi * Complex.I * ((((a + b).val : ℝ) : ℂ) / ((M : ℝ) : ℂ)) =
        (2 * Real.pi * Complex.I * ((((a.val : ℝ) : ℂ) / ((M : ℝ) : ℂ))) +
         2 * Real.pi * Complex.I * ((((b.val : ℝ) : ℂ) / ((M : ℝ) : ℂ)))) +
        ((-(q : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hrealC]
    push_cast
    ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma vkChar_neg (M : ℕ) [NeZero M] (a : ZMod M) :
    vkChar M (-a) = starRingEnd ℂ (vkChar M a) := by
  have hmul : vkChar M (-a) * vkChar M a = 1 := by
    rw [← vkChar_add, neg_add_cancel, vkChar_zero]
  have hstar : starRingEnd ℂ (vkChar M a) * vkChar M a = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, vkChar_norm]
    norm_num
  have hne : vkChar M a ≠ 0 := by
    intro h0
    have := vkChar_norm M a
    rw [h0, norm_zero] at this
    norm_num at this
  exact mul_right_cancel₀ hne (hmul.trans hstar.symm)

private lemma vkChar_nat_mul (M : ℕ) [NeZero M] (n : ℕ) (c : ZMod M) :
    vkChar M ((n : ZMod M) * c) = (vkChar M c) ^ n := by
  induction n with
  | zero => simp [vkChar_zero]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, vkChar_add, ih, pow_succ]

private lemma sum_vkChar_mul (M : ℕ) [NeZero M] (c : ZMod M) :
    ∑ a : ZMod M, vkChar M (a * c) = if c = 0 then (M : ℂ) else 0 := by
  by_cases hc : c = 0
  · subst hc
    simp [vkChar_zero]
  · simp only [hc, ↓reduceIte]
    have hMpos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
    have hbij : ∑ a : ZMod M, vkChar M (a * c) =
        ∑ n ∈ Finset.range M, (vkChar M c) ^ n := by
      cases M with
      | zero => exact absurd rfl (NeZero.ne 0)
      | succ m =>
        rw [← Fin.sum_univ_eq_sum_range (fun n => (vkChar (m + 1) c) ^ n)]
        refine Finset.sum_congr rfl fun (i : ZMod (m + 1)) _ => ?_
        have hi : i = ((i.val : ℕ) : ZMod (m + 1)) := (ZMod.natCast_zmod_val i).symm
        conv_lhs => rw [hi]
        exact vkChar_nat_mul (m + 1) i.val c
    rw [hbij]
    have hζ_ne : vkChar M c ≠ 1 := by
      intro h1
      unfold vkChar at h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨n, hn⟩
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiv : (((c.val : ℝ) : ℂ) / ((M : ℝ) : ℂ)) = (n : ℂ) := by
        apply mul_left_cancel₀ h2pi
        calc
          2 * Real.pi * Complex.I * (((c.val : ℝ) : ℂ) / ((M : ℝ) : ℂ))
              = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
          _ = 2 * Real.pi * Complex.I * (n : ℂ) := by ring
      have hdivR : (c.val : ℝ) / (M : ℝ) = (n : ℝ) := by exact_mod_cast hdiv
      have hcval_pos : 0 < c.val := by
        by_contra h0
        have : c.val = 0 := by omega
        exact hc ((ZMod.val_eq_zero c).mp this)
      have hcval_lt : c.val < M := ZMod.val_lt c
      have hgt0 : (0 : ℝ) < (n : ℝ) := by
        rw [← hdivR]; positivity
      have hlt1 : (n : ℝ) < 1 := by
        rw [← hdivR]
        rw [div_lt_one (by exact_mod_cast hMpos)]
        exact_mod_cast hcval_lt
      have hn_pos : (0 : ℤ) < n := by exact_mod_cast hgt0
      have hn_lt : n < (1 : ℤ) := by exact_mod_cast hlt1
      omega
    rw [geom_sum_eq hζ_ne]
    have hpow : (vkChar M c) ^ M = 1 := by
      rw [← vkChar_nat_mul]
      simp [vkChar_zero]
    rw [hpow, sub_self, zero_div]

private def vkVecChar (M : ℕ) {k : ℕ} (α : Fin k → ZMod M) (v : Fin k → ℤ) : ℂ :=
  ∏ j : Fin k, vkChar M (α j * (v j : ZMod M))

private lemma vkVecChar_zero (M : ℕ) {k : ℕ} (α : Fin k → ZMod M) :
    vkVecChar M α 0 = 1 := by
  simp [vkVecChar, vkChar_zero]

private lemma vkVecChar_norm (M : ℕ) {k : ℕ} (α : Fin k → ZMod M) (v : Fin k → ℤ) :
    ‖vkVecChar M α v‖ = 1 := by
  unfold vkVecChar
  rw [norm_prod]
  exact Finset.prod_eq_one fun j _ => vkChar_norm M _

private lemma vkVecChar_add (M : ℕ) [NeZero M] {k : ℕ} (α : Fin k → ZMod M) (u v : Fin k → ℤ) :
    vkVecChar M α (u + v) = vkVecChar M α u * vkVecChar M α v := by
  simp only [vkVecChar, Pi.add_apply, Int.cast_add, mul_add, vkChar_add, Finset.prod_mul_distrib]

private lemma vkVecChar_neg_arg (M : ℕ) [NeZero M] {k : ℕ} (α : Fin k → ZMod M) (v : Fin k → ℤ) :
    vkVecChar M α (-v) = starRingEnd ℂ (vkVecChar M α v) := by
  simp only [vkVecChar, Pi.neg_apply, Int.cast_neg, mul_neg, vkChar_neg, map_prod]

private lemma vkVecChar_neg_freq (M : ℕ) [NeZero M] {k : ℕ} (α : Fin k → ZMod M) (v : Fin k → ℤ) :
    vkVecChar M (-α) v = starRingEnd ℂ (vkVecChar M α v) := by
  simp only [vkVecChar, Pi.neg_apply, neg_mul, vkChar_neg, map_prod]

private lemma vkVecChar_sub (M : ℕ) [NeZero M] {k : ℕ} (α : Fin k → ZMod M) (u v : Fin k → ℤ) :
    vkVecChar M α (u - v) = vkVecChar M α u * starRingEnd ℂ (vkVecChar M α v) := by
  rw [sub_eq_add_neg, vkVecChar_add, vkVecChar_neg_arg]

private lemma zmod_intCast_eq_zero_iff_of_natAbs_lt {M : ℕ} (x : ℤ) (hx : x.natAbs < M) :
    (x : ZMod M) = 0 ↔ x = 0 := by
  constructor
  · intro h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    have hdvd : M ∣ x.natAbs := Int.natCast_dvd.mp h
    have h0 : x.natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hx
    exact Int.natAbs_eq_zero.mp h0
  · intro h; simp [h]

private lemma sum_vkVecChar_eq (M : ℕ) [NeZero M] {k : ℕ} (v : Fin k → ℤ)
    (hv : ∀ j : Fin k, (v j).natAbs < M) :
    ∑ α : Fin k → ZMod M, vkVecChar M α v =
      if (∀ j : Fin k, v j = 0) then ((M : ℂ) ^ k) else 0 := by
  have hprod : ∑ α : Fin k → ZMod M, vkVecChar M α v =
      ∏ j : Fin k, ∑ a : ZMod M, vkChar M (a * (v j : ZMod M)) := by
    simpa [vkVecChar] using
      (Fintype.prod_sum (fun (j : Fin k) (a : ZMod M) => vkChar M (a * (v j : ZMod M)))).symm
  rw [hprod]
  by_cases hall : ∀ j : Fin k, v j = 0
  · simp only [hall, ↓reduceIte]
    have hterm : ∀ j : Fin k, ∑ a : ZMod M, vkChar M (a * (0 : ZMod M)) = (M : ℂ) := by
      intro j; rw [sum_vkChar_mul]; simp
    simp [hterm, vkChar_zero]
  · simp only [hall, ↓reduceIte]
    push_neg at hall
    rcases hall with ⟨j₀, hj₀⟩
    refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
    rw [sum_vkChar_mul]
    have hne : (v j₀ : ZMod M) ≠ 0 := by
      intro h0
      exact hj₀ ((zmod_intCast_eq_zero_iff_of_natAbs_lt (v j₀) (hv j₀)).mp h0)
    simp [hne]

private lemma natAbs_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)

private lemma vkVecChar_sum_finset {ι : Type*} (M : ℕ) [NeZero M] {k : ℕ}
    (α : Fin k → ZMod M) (S : Finset ι) (f : ι → Fin k → ℤ) :
    vkVecChar M α (∑ i ∈ S, f i) = ∏ i ∈ S, vkVecChar M α (f i) := by
  classical
  refine Finset.induction_on S ?_ ?_
  · simp [vkVecChar_zero]
  · intro a t ha ih
    rw [Finset.sum_insert ha, Finset.prod_insert ha, vkVecChar_add, ih]

private lemma vkVecChar_sum {ι : Type*} [Fintype ι] (M : ℕ) [NeZero M] {k : ℕ}
    (α : Fin k → ZMod M) (f : ι → Fin k → ℤ) :
    vkVecChar M α (∑ i, f i) = ∏ i, vkVecChar M α (f i) :=
  vkVecChar_sum_finset M α Finset.univ f

private lemma sum_prod_fun {α β : Type*} [Fintype α] [Fintype β] {γ : Type*}
    [AddCommMonoid γ] (f : α → β → γ) :
    ∑ p : α × β, f p.1 p.2 = ∑ a, ∑ b, f a b := by
  rw [Fintype.sum_prod_type]

/-! ### Vectors attached to a tuple, residues, and the solution sets -/

/-- The `z`-vector `(∑_i Ψ_j(z_i))_{j<k}`. -/
private def vk34V (k : ℕ) (P : ℝ) (Ψ : Fin k → Polynomial ℤ) (z : Fin k → Fin ⌊P⌋₊) : Fin k → ℤ :=
  fun j => ∑ i : Fin k, (Ψ j).eval (((z i).val + 1 : ℕ) : ℤ)

/-- The `x`-vector `(q^{j+1} (u+1)^{j+1})_{j<k}` of a single coordinate `u : Fin ⌊Q⌋₊`. -/
private def vk34U (k q : ℕ) (Q : ℝ) (u : Fin ⌊Q⌋₊) : Fin k → ℤ :=
  fun j => (q : ℤ) ^ (j.val + 1) * (((u.val + 1 : ℕ) : ℤ) ^ (j.val + 1))

/-- The full equation vector of a tuple `(z,w,x,y)`. -/
private def vk34W (k s q : ℕ) (P Q : ℝ) (Ψ : Fin k → Polynomial ℤ)
    (z w : Fin k → Fin ⌊P⌋₊) (x y : Fin s → Fin ⌊Q⌋₊) : Fin k → ℤ :=
  vk34V k P Ψ z - vk34V k P Ψ w + (∑ i : Fin s, vk34U k q Q (x i)) -
    (∑ i : Fin s, vk34U k q Q (y i))

/-- The singular-locus complement `p ∤ J_{k-d}(z; Ψ)` as a type. -/
private abbrev vk34TZ (k d : ℕ) (P : ℝ) (Ψ : Fin k → Polynomial ℤ) (p : ℕ) : Type :=
  {z : Fin k → Fin ⌊P⌋₊ //
    ¬ (p : ℤ) ∣ VKJacFirst k d Ψ (fun i => (((z i).val + 1 : ℕ) : ℤ))}

/-- The residue vector `((x_i + 1) mod p)_i` of an `x`-tuple. -/
private def vk34ρ (p : ℕ) {s : ℕ} {Q : ℝ} (x : Fin s → Fin ⌊Q⌋₊) : Fin s → ZMod p :=
  fun i => (((x i).val + 1 : ℕ) : ZMod p)

/-- Equation vector of a point of `vk34Quad`. -/
private def vk34Wq (k s d : ℕ) (P Q : ℝ) (Ψ : Fin k → Polynomial ℤ) (p : ℕ)
    (Pr : (Fin s → Fin ⌊Q⌋₊) → Prop) (q : ℕ)
    (t : (vk34TZ k d P Ψ p × vk34TZ k d P Ψ p) ×
      ({x : Fin s → Fin ⌊Q⌋₊ // Pr x} × {x : Fin s → Fin ⌊Q⌋₊ // Pr x})) : Fin k → ℤ :=
  vk34W k s q P Q Ψ t.1.1.1 t.1.2.1 t.2.1.1 t.2.2.1

/-! ### Membership in `VKFibre` and the fibre-rigidity lemma -/

private lemma mem_vk34Fibre {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    {s d : ℕ} {w : Fin d → R} {c : Fin s → R} :
    c ∈ VKFibre s d w ↔ ∀ j : Fin d, ∑ i : Fin s, (c i) ^ ((j : ℕ) + 1) = w j := by
  simp [VKFibre]

/-- **Fibre rigidity** (Ford p. 15): if `d ≤ k`, `1 ≤ q` and `Ψ` has type `(d,T)`, then
the equations of `VKCountKCond` force `∑_i x_i^{j+1} = ∑_i y_i^{j+1}` for `1 ≤ j ≤ d`,
so the residue vectors of `x` and `y` lie in the same fibre of `(ZMod p)^d`. -/
private lemma vk34_same_fibre (k s d : ℕ) (P Q : ℝ) (T : ℤ) (Ψ : Fin k → Polynomial ℤ)
    (q p : ℕ) (hq : 1 ≤ q) (hΨ : VKPolyType k d T Ψ) (hdk : d ≤ k)
    (z w : Fin k → Fin ⌊P⌋₊) (x y : Fin s → Fin ⌊Q⌋₊)
    (h : ∀ j : Fin k, vk34W k s q P Q Ψ z w x y j = 0) :
    ∀ j : Fin d, ∑ i : Fin s, (vk34ρ p x i) ^ ((j : ℕ) + 1) =
      ∑ i : Fin s, (vk34ρ p y i) ^ ((j : ℕ) + 1) := by
  obtain ⟨m, hm⟩ := hΨ
  intro j
  have hjk : j.val < k := lt_of_lt_of_le j.isLt hdk
  let j' : Fin k := ⟨j.val, hjk⟩
  have hj'd : j'.val + 1 ≤ d := by
    dsimp [j']; omega
  have hPsi0 : Ψ j' = 0 := (hm j').1 hj'd
  have hh := h j'
  have hqne : (q : ℤ) ^ (j.val + 1) ≠ 0 := by
    have hq1 : (1 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
    positivity
  -- unfold the equation vector at `j'`
  have hD : (∑ i : Fin s, (((x i).val + 1 : ℕ) : ℤ) ^ (j.val + 1)) -
      (∑ i : Fin s, (((y i).val + 1 : ℕ) : ℤ) ^ (j.val + 1)) = 0 := by
    simp only [vk34W, vk34V, vk34U, Pi.add_apply, Pi.sub_apply, Finset.sum_apply,
      hPsi0, Polynomial.eval_zero, sub_self, Finset.sum_const_zero, zero_add] at hh
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_sub] at hh
    rcases mul_eq_zero.mp hh with h1 | h1
    · exact absurd h1 hqne
    · exact h1
  -- reduce modulo `p`
  have hcast : (((∑ i : Fin s, (((x i).val + 1 : ℕ) : ℤ) ^ (j.val + 1)) -
      (∑ i : Fin s, (((y i).val + 1 : ℕ) : ℤ) ^ (j.val + 1)) : ℤ) : ZMod p) = 0 := by
    rw [hD]
    simp
  simp only [Int.cast_sub, Int.cast_sum, Int.cast_pow, Int.cast_natCast] at hcast
  exact sub_eq_zero.mp hcast


/-! ### Exponential sums and the master identity -/

/-- The character sum over the nonsingular `z`-locus. -/
private def vk34F (M k d : ℕ) (P : ℝ) (Ψ : Fin k → Polynomial ℤ) (p : ℕ)
    (α : Fin k → ZMod M) : ℂ :=
  ∑ z : vk34TZ k d P Ψ p, vkVecChar M α (vk34V k P Ψ z.1)

/-- The character sum over an `x`-family `Pr`. -/
private def vk34g (M k s q : ℕ) (Q : ℝ) (Pr : (Fin s → Fin ⌊Q⌋₊) → Prop)
    (α : Fin k → ZMod M) : ℂ :=
  ∑ x : {x : Fin s → Fin ⌊Q⌋₊ // Pr x}, vkVecChar M α (∑ i : Fin s, vk34U k q Q (x.1 i))

private lemma vk34_F_mul_star (M k d : ℕ) [NeZero M] (P : ℝ)
    (Ψ : Fin k → Polynomial ℤ) (p : ℕ) (α : Fin k → ZMod M) :
    vk34F M k d P Ψ p α * starRingEnd ℂ (vk34F M k d P Ψ p α) =
      ∑ zw : vk34TZ k d P Ψ p × vk34TZ k d P Ψ p,
        vkVecChar M α (vk34V k P Ψ zw.1.1 - vk34V k P Ψ zw.2.1) := by
  have hstar : starRingEnd ℂ (vk34F M k d P Ψ p α) =
      ∑ z : vk34TZ k d P Ψ p, vkVecChar M α (-(vk34V k P Ψ z.1)) := by
    simp only [vk34F]
    rw [map_sum]
    exact Finset.sum_congr rfl fun z _ => (vkVecChar_neg_arg M α _).symm
  rw [hstar, vk34F]
  rw [Fintype.sum_mul_sum]
  rw [← Fintype.sum_prod_type (f := fun zw : vk34TZ k d P Ψ p × vk34TZ k d P Ψ p =>
    vkVecChar M α (vk34V k P Ψ zw.1.1) * vkVecChar M α (-(vk34V k P Ψ zw.2.1)))]
  refine Finset.sum_congr rfl fun zw _ => ?_
  rw [← vkVecChar_add]
  congr 1

private lemma vk34_g_mul_star (M k s q : ℕ) [NeZero M] (Q : ℝ)
    (Pr : (Fin s → Fin ⌊Q⌋₊) → Prop) (α : Fin k → ZMod M) :
    vk34g M k s q Q Pr α * starRingEnd ℂ (vk34g M k s q Q Pr α) =
      ∑ xy : {x : Fin s → Fin ⌊Q⌋₊ // Pr x} × {x : Fin s → Fin ⌊Q⌋₊ // Pr x},
        vkVecChar M α ((∑ i : Fin s, vk34U k q Q (xy.1.1 i)) -
          (∑ i : Fin s, vk34U k q Q (xy.2.1 i))) := by
  have hstar : starRingEnd ℂ (vk34g M k s q Q Pr α) =
      ∑ x : {x : Fin s → Fin ⌊Q⌋₊ // Pr x},
        vkVecChar M α (-(∑ i : Fin s, vk34U k q Q (x.1 i))) := by
    simp only [vk34g]
    rw [map_sum]
    exact Finset.sum_congr rfl fun x _ => (vkVecChar_neg_arg M α _).symm
  rw [hstar, vk34g]
  rw [Fintype.sum_mul_sum]
  rw [← Fintype.sum_prod_type (f := fun xy :
      {x : Fin s → Fin ⌊Q⌋₊ // Pr x} × {x : Fin s → Fin ⌊Q⌋₊ // Pr x} =>
    vkVecChar M α (∑ i : Fin s, vk34U k q Q (xy.1.1 i)) *
      vkVecChar M α (-(∑ i : Fin s, vk34U k q Q (xy.2.1 i))))]
  refine Finset.sum_congr rfl fun xy _ => ?_
  rw [← vkVecChar_add]
  congr 1

/-- **Master identity** (Ford's discrete Parseval / orthogonality step): the average over
all characters `α : Fin k → ZMod M` of `|F α|² |g α|²` counts the solutions of the system
`W = 0` in the family `Pr`. -/
private lemma vk34_master (M k s d q p : ℕ) [NeZero M] (P Q : ℝ)
    (Ψ : Fin k → Polynomial ℤ) (Pr : (Fin s → Fin ⌊Q⌋₊) → Prop)
    (hw : ∀ t : (vk34TZ k d P Ψ p × vk34TZ k d P Ψ p) ×
        ({x : Fin s → Fin ⌊Q⌋₊ // Pr x} × {x : Fin s → Fin ⌊Q⌋₊ // Pr x}),
        ∀ j : Fin k, (vk34Wq k s d P Q Ψ p Pr q t j).natAbs < M) :
    ∑ α : Fin k → ZMod M,
        vk34F M k d P Ψ p α * starRingEnd ℂ (vk34F M k d P Ψ p α) *
          vk34g M k s q Q Pr α * starRingEnd ℂ (vk34g M k s q Q Pr α)
      = (M : ℂ) ^ k *
        ((Fintype.card {t : (vk34TZ k d P Ψ p × vk34TZ k d P Ψ p) ×
            ({x : Fin s → Fin ⌊Q⌋₊ // Pr x} × {x : Fin s → Fin ⌊Q⌋₊ // Pr x}) //
            ∀ j : Fin k, vk34Wq k s d P Q Ψ p Pr q t j = 0} : ℕ) : ℂ) := by
  have hexp : ∀ α : Fin k → ZMod M,
      vk34F M k d P Ψ p α * starRingEnd ℂ (vk34F M k d P Ψ p α) *
          vk34g M k s q Q Pr α * starRingEnd ℂ (vk34g M k s q Q Pr α)
        = ∑ t : (vk34TZ k d P Ψ p × vk34TZ k d P Ψ p) ×
            ({x : Fin s → Fin ⌊Q⌋₊ // Pr x} × {x : Fin s → Fin ⌊Q⌋₊ // Pr x}),
            vkVecChar M α (vk34Wq k s d P Q Ψ p Pr q t) := by
    intro α
    have hr : vk34F M k d P Ψ p α * starRingEnd ℂ (vk34F M k d P Ψ p α) *
        vk34g M k s q Q Pr α * starRingEnd ℂ (vk34g M k s q Q Pr α)
        = (vk34F M k d P Ψ p α * starRingEnd ℂ (vk34F M k d P Ψ p α)) *
          (vk34g M k s q Q Pr α * starRingEnd ℂ (vk34g M k s q Q Pr α)) := by ring
    rw [hr, vk34_F_mul_star, vk34_g_mul_star]
    rw [Fintype.sum_mul_sum]
    rw [← Fintype.sum_prod_type (f := fun t :
        (vk34TZ k d P Ψ p × vk34TZ k d P Ψ p) ×
          ({x : Fin s → Fin ⌊Q⌋₊ // Pr x} × {x : Fin s → Fin ⌊Q⌋₊ // Pr x}) =>
      vkVecChar M α (vk34V k P Ψ t.1.1.1 - vk34V k P Ψ t.1.2.1) *
        vkVecChar M α ((∑ i : Fin s, vk34U k q Q (t.2.1.1 i)) -
          (∑ i : Fin s, vk34U k q Q (t.2.2.1 i))))]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← vkVecChar_add]
    congr 1
    simp only [vk34Wq, vk34W]
    abel
  calc ∑ α : Fin k → ZMod M,
        vk34F M k d P Ψ p α * starRingEnd ℂ (vk34F M k d P Ψ p α) *
          vk34g M k s q Q Pr α * starRingEnd ℂ (vk34g M k s q Q Pr α)
      = ∑ α : Fin k → ZMod M, ∑ t : (vk34TZ k d P Ψ p × vk34TZ k d P Ψ p) ×
            ({x : Fin s → Fin ⌊Q⌋₊ // Pr x} × {x : Fin s → Fin ⌊Q⌋₊ // Pr x}),
            vkVecChar M α (vk34Wq k s d P Q Ψ p Pr q t) := by
        refine Finset.sum_congr rfl fun α _ => hexp α
    _ = ∑ t : (vk34TZ k d P Ψ p × vk34TZ k d P Ψ p) ×
            ({x : Fin s → Fin ⌊Q⌋₊ // Pr x} × {x : Fin s → Fin ⌊Q⌋₊ // Pr x}),
          ∑ α : Fin k → ZMod M, vkVecChar M α (vk34Wq k s d P Q Ψ p Pr q t) :=
        Finset.sum_comm
    _ = ∑ t : (vk34TZ k d P Ψ p × vk34TZ k d P Ψ p) ×
            ({x : Fin s → Fin ⌊Q⌋₊ // Pr x} × {x : Fin s → Fin ⌊Q⌋₊ // Pr x}),
          (if ∀ j : Fin k, vk34Wq k s d P Q Ψ p Pr q t j = 0 then (M : ℂ) ^ k else 0) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        exact sum_vkVecChar_eq M (vk34Wq k s d P Q Ψ p Pr q t) (hw t)
    _ = (M : ℂ) ^ k *
        ((Fintype.card {t : (vk34TZ k d P Ψ p × vk34TZ k d P Ψ p) ×
            ({x : Fin s → Fin ⌊Q⌋₊ // Pr x} × {x : Fin s → Fin ⌊Q⌋₊ // Pr x}) //
            ∀ j : Fin k, vk34Wq k s d P Q Ψ p Pr q t j = 0} : ℕ) : ℂ) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        rw [mul_comm ((M : ℂ) ^ k)]
        congr 1
        exact congrArg Nat.cast (Fintype.card_subtype
          (fun t : (vk34TZ k d P Ψ p × vk34TZ k d P Ψ p) ×
            ({x : Fin s → Fin ⌊Q⌋₊ // Pr x} × {x : Fin s → Fin ⌊Q⌋₊ // Pr x}) =>
            ∀ j : Fin k, vk34Wq k s d P Q Ψ p Pr q t j = 0)).symm

/-! ### Factorisation over residue classes mod `p` -/

/-- The character sum over the single-coordinate residue class `b : ZMod p`. -/
private def vk34G (M k q p : ℕ) (Q : ℝ) (b : ZMod p) (α : Fin k → ZMod M) : ℂ :=
  ∑ u : {u : Fin ⌊Q⌋₊ // (((u.val + 1 : ℕ)) : ZMod p) = b},
    vkVecChar M α (vk34U k q Q u.1)

/-- The fibre sum of a fixed residue vector `c : Fin s → ZMod p` factorises as a product. -/
private lemma vk34_sum_fibre_map (M k s q p : ℕ) [NeZero M] (Q : ℝ)
    (c : Fin s → ZMod p) (α : Fin k → ZMod M) :
    ∑ x : {x : Fin s → Fin ⌊Q⌋₊ // ∀ i, (((x i).val + 1 : ℕ) : ZMod p) = c i},
        vkVecChar M α (∑ i : Fin s, vk34U k q Q (x.1 i))
      = ∏ i : Fin s, vk34G M k q p Q (c i) α := by
  classical
  let e : {x : Fin s → Fin ⌊Q⌋₊ // ∀ i, (((x i).val + 1 : ℕ) : ZMod p) = c i} ≃
      (∀ i : Fin s, {u : Fin ⌊Q⌋₊ // (((u.val + 1 : ℕ)) : ZMod p) = c i}) :=
    { toFun := fun x i => ⟨x.1 i, x.2 i⟩
      invFun := fun f => ⟨fun i => (f i).1, fun i => (f i).2⟩
      left_inv := fun x => by apply Subtype.ext; funext i; rfl
      right_inv := fun f => by funext i; apply Subtype.ext; rfl }
  have h1 : ∑ x : {x : Fin s → Fin ⌊Q⌋₊ // ∀ i, (((x i).val + 1 : ℕ) : ZMod p) = c i},
        vkVecChar M α (∑ i : Fin s, vk34U k q Q (x.1 i))
      = ∑ f : (∀ i : Fin s, {u : Fin ⌊Q⌋₊ // (((u.val + 1 : ℕ)) : ZMod p) = c i}),
          vkVecChar M α (∑ i : Fin s, vk34U k q Q ((f i).1)) :=
    Fintype.sum_equiv e
      (fun x : {x : Fin s → Fin ⌊Q⌋₊ // ∀ i, (((x i).val + 1 : ℕ) : ZMod p) = c i} =>
        vkVecChar M α (∑ i : Fin s, vk34U k q Q (x.1 i)))
      (fun f : (∀ i : Fin s, {u : Fin ⌊Q⌋₊ // (((u.val + 1 : ℕ)) : ZMod p) = c i}) =>
        vkVecChar M α (∑ i : Fin s, vk34U k q Q ((f i).1))) (fun x => rfl)
  rw [h1]
  calc ∑ f : (∀ i : Fin s, {u : Fin ⌊Q⌋₊ // (((u.val + 1 : ℕ)) : ZMod p) = c i}),
          vkVecChar M α (∑ i : Fin s, vk34U k q Q ((f i).1))
      = ∑ f : (∀ i : Fin s, {u : Fin ⌊Q⌋₊ // (((u.val + 1 : ℕ)) : ZMod p) = c i}),
          ∏ i : Fin s, vkVecChar M α (vk34U k q Q ((f i).1)) := by
        refine Finset.sum_congr rfl fun f _ => ?_
        exact vkVecChar_sum_finset M α Finset.univ (fun i => vk34U k q Q ((f i).1))
    _ = ∏ i : Fin s, ∑ u : {u : Fin ⌊Q⌋₊ // (((u.val + 1 : ℕ)) : ZMod p) = c i},
          vkVecChar M α (vk34U k q Q u.1) :=
        (Fintype.prod_sum (fun (i : Fin s)
          (u : {u : Fin ⌊Q⌋₊ // (((u.val + 1 : ℕ)) : ZMod p) = c i}) =>
          vkVecChar M α (vk34U k q Q u.1))).symm

/-- Splitting `g` over a set `C` of residue vectors. -/
private lemma vk34_g_Xc (M k s q p : ℕ) [NeZero M] [NeZero p] (Q : ℝ)
    (C : Finset (Fin s → ZMod p)) (α : Fin k → ZMod M) :
    (∑ x : {x : Fin s → Fin ⌊Q⌋₊ // vk34ρ p x ∈ C},
        vkVecChar M α (∑ i : Fin s, vk34U k q Q (x.1 i)))
      = ∑ c ∈ C, ∏ i : Fin s, vk34G M k q p Q (c i) α := by
  classical
  let Gl : (Fin s → Fin ⌊Q⌋₊) → ℂ :=
    fun x => vkVecChar M α (∑ i : Fin s, vk34U k q Q (x i))
  let S : Finset (Fin s → Fin ⌊Q⌋₊) :=
    Finset.univ.filter (fun x : Fin s → Fin ⌊Q⌋₊ => vk34ρ p x ∈ C)
  have hL : (∑ x : {x : Fin s → Fin ⌊Q⌋₊ // vk34ρ p x ∈ C},
        vkVecChar M α (∑ i : Fin s, vk34U k q Q (x.1 i)))
      = ∑ x in S, Gl x := by
    rw [Finset.sum_subtype (p := fun x : Fin s → Fin ⌊Q⌋₊ => vk34ρ p x ∈ C)
      (s := S) (h := fun x => by simp [S]) (f := Gl)]
  rw [hL]
  have hfw := Finset.sum_fiberwise (s := S)
    (g := fun x : Fin s → Fin ⌊Q⌋₊ => vk34ρ p x) (f := Gl)
  rw [← hfw]
  have hzero : ∀ j ∈ (Finset.univ : Finset (Fin s → ZMod p)), j ∉ C →
      ∑ x ∈ S.filter (fun x : Fin s → Fin ⌊Q⌋₊ => vk34ρ p x = j), Gl x = 0 := by
    intro j _ hj
    apply Finset.sum_eq_zero
    intro x hx
    simp only [Finset.mem_filter, S, Finset.mem_univ, true_and] at hx
    exact absurd (hx.2 ▸ hx.1) hj
  rw [← Finset.sum_subset (Finset.subset_univ C) hzero]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hfib : S.filter (fun x : Fin s → Fin ⌊Q⌋₊ => vk34ρ p x = c) =
      Finset.univ.filter (fun x : Fin s → Fin ⌊Q⌋₊ => ∀ i, vk34ρ p x i = c i) := by
    ext x
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩ i
      rw [h2]
    · intro h
      refine ⟨?_, funext h⟩
      rw [funext h]
      exact hc
  rw [hfib]
  rw [Finset.sum_subtype (p := fun x : Fin s → Fin ⌊Q⌋₊ => ∀ i, vk34ρ p x i = c i)
      (s := Finset.univ.filter
        (fun x : Fin s → Fin ⌊Q⌋₊ => ∀ i, vk34ρ p x i = c i))
      (h := fun x => by simp) (f := Gl)]
  exact vk34_sum_fibre_map M k s q p Q c α

/-! ### Size bounds and the character modulus `M` -/

/-- Sum of the absolute values of all polynomial values at the possible `z`-coordinates;
the analogue of `vkS46MaxΨ`. -/
private def vk34MaxΨ (k : ℕ) (P : ℝ) (Ψ : Fin k → Polynomial ℤ) : ℕ :=
  ∑ j : Fin k, ∑ z : Fin ⌊P⌋₊, ((Ψ j).eval (((z.val + 1 : ℕ) : ℤ))).natAbs

/-- Bound for the `x`-vectors `vk34U`. -/
private def vk34MaxU (k q : ℕ) (Q : ℝ) : ℕ :=
  (q + 1) ^ k * (⌊Q⌋₊ + 1) ^ k

/-- The character modulus `M`: larger than twice every `natAbs` of a coordinate of `W`. -/
private def vk34M (k s q : ℕ) (P Q : ℝ) (Ψ : Fin k → Polynomial ℤ) : ℕ :=
  2 * k * (vk34MaxΨ k P Ψ + 1) + (2 * s + 1) * (vk34MaxU k q Q + 1) + 1

private lemma vk34M_pos (k s q : ℕ) (P Q : ℝ) (Ψ : Fin k → Polynomial ℤ) :
    0 < vk34M k s q P Q Ψ := by
  unfold vk34M
  exact Nat.succ_pos _

private lemma vk34U_natAbs_le (k q : ℕ) (Q : ℝ) (j : Fin k) (u : Fin ⌊Q⌋₊) :
    (vk34U k q Q u j).natAbs ≤ vk34MaxU k q Q := by
  unfold vk34U vk34MaxU
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_ofNat]
  have hq : q ^ (j.val + 1) ≤ (q + 1) ^ k := by
    calc q ^ (j.val + 1) ≤ (q + 1) ^ (j.val + 1) :=
          Nat.pow_le_pow_left (Nat.le_succ q) _
      _ ≤ (q + 1) ^ k := Nat.pow_le_pow_right (by omega) j.isLt
  have hu : (((u.val + 1 : ℕ) : ℤ)).natAbs ≤ ⌊Q⌋₊ + 1 := by
    rw [Int.natAbs_ofNat]
    have := u.isLt
    omega
  have hupow : (((u.val + 1 : ℕ) : ℤ)).natAbs ^ (j.val + 1) ≤ (⌊Q⌋₊ + 1) ^ k := by
    calc (((u.val + 1 : ℕ) : ℤ)).natAbs ^ (j.val + 1)
        ≤ (⌊Q⌋₊ + 1) ^ (j.val + 1) := Nat.pow_le_pow_left hu _
      _ ≤ (⌊Q⌋₊ + 1) ^ k := Nat.pow_le_pow_right (by omega) j.isLt
  exact Nat.mul_le_mul hq hupow

private lemma vk34V_natAbs_le (k : ℕ) (P : ℝ) (Ψ : Fin k → Polynomial ℤ)
    (z : Fin k → Fin ⌊P⌋₊) (j : Fin k) :
    (vk34V k P Ψ z j).natAbs ≤ k * vk34MaxΨ k P Ψ := by
  unfold vk34V
  calc (∑ i : Fin k, (Ψ j).eval (((z i).val + 1 : ℕ) : ℤ)).natAbs
      ≤ ∑ i : Fin k, ((Ψ j).eval (((z i).val + 1 : ℕ) : ℤ)).natAbs := natAbs_sum_le _ _
    _ ≤ ∑ _i : Fin k, vk34MaxΨ k P Ψ := by
          refine Finset.sum_le_sum fun i _ => ?_
          unfold vk34MaxΨ
          refine le_trans ?_ (Finset.single_le_sum
            (f := fun j' : Fin k =>
              ∑ z' : Fin ⌊P⌋₊, ((Ψ j').eval (((z'.val + 1 : ℕ) : ℤ))).natAbs)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
          exact Finset.single_le_sum
            (f := fun z' : Fin ⌊P⌋₊ => ((Ψ j).eval (((z'.val + 1 : ℕ) : ℤ))).natAbs)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ (z i))
    _ = k * vk34MaxΨ k P Ψ := by simp [mul_comm]

private lemma vk34W_natAbs_lt (k s q : ℕ) (P Q : ℝ) (Ψ : Fin k → Polynomial ℤ)
    (z w : Fin k → Fin ⌊P⌋₊) (x y : Fin s → Fin ⌊Q⌋₊) (j : Fin k) :
    (vk34W k s q P Q Ψ z w x y j).natAbs < vk34M k s q P Q Ψ := by
  set maxΨ := vk34MaxΨ k P Ψ
  set maxU := vk34MaxU k q Q
  have hV : ((vk34V k P Ψ z - vk34V k P Ψ w) j).natAbs ≤ 2 * k * maxΨ := by
    rw [Pi.sub_apply]
    calc ((vk34V k P Ψ z) j - (vk34V k P Ψ w) j).natAbs
        ≤ ((vk34V k P Ψ z) j).natAbs + ((vk34V k P Ψ w) j).natAbs := Int.natAbs_sub_le _ _
      _ ≤ k * maxΨ + k * maxΨ :=
          Nat.add_le_add (vk34V_natAbs_le k P Ψ z j) (vk34V_natAbs_le k P Ψ w j)
      _ = 2 * k * maxΨ := by ring
  have hUx : ((∑ i : Fin s, vk34U k q Q (x i)) j).natAbs ≤ s * maxU := by
    rw [Finset.sum_apply]
    calc (∑ i : Fin s, vk34U k q Q (x i) j).natAbs
        ≤ ∑ i : Fin s, (vk34U k q Q (x i) j).natAbs := natAbs_sum_le _ _
      _ ≤ ∑ _i : Fin s, maxU := by
          refine Finset.sum_le_sum fun i _ => vk34U_natAbs_le k q Q j (x i)
      _ = s * maxU := by simp
  have hUy : ((∑ i : Fin s, vk34U k q Q (y i)) j).natAbs ≤ s * maxU := by
    rw [Finset.sum_apply]
    calc (∑ i : Fin s, vk34U k q Q (y i) j).natAbs
        ≤ ∑ i : Fin s, (vk34U k q Q (y i) j).natAbs := natAbs_sum_le _ _
      _ ≤ ∑ _i : Fin s, maxU := by
          refine Finset.sum_le_sum fun i _ => vk34U_natAbs_le k q Q j (y i)
      _ = s * maxU := by simp
  have hall : (vk34W k s q P Q Ψ z w x y j).natAbs ≤ 2 * k * maxΨ + 2 * s * maxU := by
    unfold vk34W
    rw [Pi.sub_apply, Pi.add_apply, Pi.sub_apply]
    calc (((vk34V k P Ψ z - vk34V k P Ψ w) j +
            (∑ i : Fin s, vk34U k q Q (x i)) j) -
          (∑ i : Fin s, vk34U k q Q (y i)) j).natAbs
        ≤ (((vk34V k P Ψ z - vk34V k P Ψ w) j +
            (∑ i : Fin s, vk34U k q Q (x i)) j)).natAbs +
          ((∑ i : Fin s, vk34U k q Q (y i)) j).natAbs := Int.natAbs_sub_le _ _
      _ ≤ ((vk34V k P Ψ z - vk34V k P Ψ w) j).natAbs +
            ((∑ i : Fin s, vk34U k q Q (x i)) j).natAbs +
          ((∑ i : Fin s, vk34U k q Q (y i)) j).natAbs :=
          Nat.add_le_add_right (Int.natAbs_add_le _ _) _
      _ ≤ 2 * k * maxΨ + s * maxU + s * maxU :=
          Nat.add_le_add (Nat.add_le_add hV hUx) hUy
      _ = 2 * k * maxΨ + 2 * s * maxU := by ring
  have h1 : 2 * k * maxΨ ≤ 2 * k * (maxΨ + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
  have h2 : 2 * s * maxU ≤ (2 * s + 1) * (maxU + 1) := by
    calc 2 * s * maxU ≤ 2 * s * (maxU + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
      _ ≤ (2 * s + 1) * (maxU + 1) := Nat.mul_le_mul_right _ (Nat.le_succ _)
  have h3 : 2 * k * maxΨ + 2 * s * maxU <
      2 * k * (maxΨ + 1) + (2 * s + 1) * (maxU + 1) + 1 := by omega
  exact lt_of_le_of_lt hall h3


/-! ### Unfolding `vk34W` and the real form of the master identity -/

private lemma vk34W_apply_eq (k s q : ℕ) (P Q : ℝ) (Ψ : Fin k → Polynomial ℤ)
    (z w : Fin k → Fin ⌊P⌋₊) (x y : Fin s → Fin ⌊Q⌋₊) (j : Fin k) :
    vk34W k s q P Q Ψ z w x y j =
      (∑ i : Fin k, ((Ψ j).eval (((z i).val + 1 : ℕ) : ℤ) -
                     (Ψ j).eval (((w i).val + 1 : ℕ) : ℤ))) +
        (q : ℤ) ^ (j.val + 1) *
          (∑ i : Fin s, ((((x i).val + 1 : ℕ) : ℤ) ^ (j.val + 1) -
                         (((y i).val + 1 : ℕ) : ℤ) ^ (j.val + 1))) := by
  simp only [vk34W, vk34V, vk34U, Pi.add_apply, Pi.sub_apply, Finset.sum_apply,
    Finset.sum_sub_distrib, Finset.mul_sum, mul_sub]
  ring

/-- The master identity in real form: the average of `‖F‖² ‖g‖²` over all characters
`s α : Fin k → ZMod M` counts the solutions of `W = 0` in the family `Pr`. -/
private lemma vk34_master_real (M k s d q p : ℕ) [NeZero M] (P Q : ℝ)
    (Ψ : Fin k → Polynomial ℤ) (Pr : (Fin s → Fin ⌊Q⌋₊) → Prop)
    (hw : ∀ t : (vk34TZ k d P Ψ p × vk34TZ k d P Ψ p) ×
        ({x : Fin s → Fin ⌊Q⌋₊ // Pr x} × {x : Fin s → Fin ⌊Q⌋₊ // Pr x}),
        ∀ j : Fin k, (vk34Wq k s d P Q Ψ p Pr q t j).natAbs < M) :
    (M : ℝ) ^ k * (Fintype.card {t : (vk34TZ k d P Ψ p × vk34TZ k d P Ψ p) ×
        ({x : Fin s → Fin ⌊Q⌋₊ // Pr x} × {x : Fin s → Fin ⌊Q⌋₊ // Pr x}) //
        ∀ j : Fin k, vk34Wq k s d P Q Ψ p Pr q t j = 0} : ℝ)
      = ∑ α : Fin k → ZMod M,
          ‖vk34F M k d P Ψ p α‖ ^ 2 * ‖vk34g M k s q Q Pr α‖ ^ 2 := by
  classical
  have h := vk34_master M k s d q p P Q Ψ Pr hw
  have hL : (∑ α : Fin k → ZMod M,
      vk34F M k d P Ψ p α * starRingEnd ℂ (vk34F M k d P Ψ p α) *
        vk34g M k s q Q Pr α * starRingEnd ℂ (vk34g M k s q Q Pr α))
      = ((∑ α : Fin k → ZMod M,
          ‖vk34F M k d P Ψ p α‖ ^ 2 * ‖vk34g M k s q Q Pr α‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [show vk34F M k d P Ψ p α * starRingEnd ℂ (vk34F M k d P Ψ p α) *
        vk34g M k s q Q Pr α * starRingEnd ℂ (vk34g M k s q Q Pr α)
        = (vk34F M k d P Ψ p α * starRingEnd ℂ (vk34F M k d P Ψ p α)) *
          (vk34g M k s q Q Pr α * starRingEnd ℂ (vk34g M k s q Q Pr α)) by ring]
    rw [Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_mul,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  have hR : (M : ℂ) ^ k *
      ((Fintype.card {t : (vk34TZ k d P Ψ p × vk34TZ k d P Ψ p) ×
        ({x : Fin s → Fin ⌊Q⌋₊ // Pr x} × {x : Fin s → Fin ⌊Q⌋₊ // Pr x}) //
        ∀ j : Fin k, vk34Wq k s d P Q Ψ p Pr q t j = 0} : ℕ) : ℂ)
      = (((M : ℝ) ^ k * (Fintype.card {t : (vk34TZ k d P Ψ p × vk34TZ k d P Ψ p) ×
        ({x : Fin s → Fin ⌊Q⌋₊ // Pr x} × {x : Fin s → Fin ⌊Q⌋₊ // Pr x}) //
        ∀ j : Fin k, vk34Wq k s d P Q Ψ p Pr q t j = 0} : ℝ) : ℝ) : ℂ) := by
    push_cast
    ring
  have hEq : ((∑ α : Fin k → ZMod M,
      ‖vk34F M k d P Ψ p α‖ ^ 2 * ‖vk34g M k s q Q Pr α‖ ^ 2 : ℝ) : ℂ)
      = (((M : ℝ) ^ k * (Fintype.card {t : (vk34TZ k d P Ψ p × vk34TZ k d P Ψ p) ×
        ({x : Fin s → Fin ⌊Q⌋₊ // Pr x} × {x : Fin s → Fin ⌊Q⌋₊ // Pr x}) //
        ∀ j : Fin k, vk34Wq k s d P Q Ψ p Pr q t j = 0} : ℝ) : ℝ) : ℂ) := by
    rw [← hL, h, hR]
  exact (Complex.ofReal_inj.mp hEq).symm

/-! ### The bridge `S_3(p) = #{t : Quad True // W t = 0}` -/

private lemma vk34_card_S3 (k s d : ℕ) (P Q : ℝ) (Ψ : Fin k → Polynomial ℤ)
    (q p : ℕ) (hp : p.Prime) :
    Fintype.card {t : (vk34TZ k d P Ψ p × vk34TZ k d P Ψ p) ×
        ({x : Fin s → Fin ⌊Q⌋₊ // (fun _ => True) x} ×
          {x : Fin s → Fin ⌊Q⌋₊ // (fun _ => True) x}) //
        ∀ j : Fin k, vk34Wq k s d P Q Ψ p (fun _ => True) q t j = 0}
      = VKS3Count k s d P Q Ψ q p := by
  classical
  let Qd := (vk34TZ k d P Ψ p × vk34TZ k d P Ψ p) ×
      ({x : Fin s → Fin ⌊Q⌋₊ // (fun _ => True) x} ×
        {x : Fin s → Fin ⌊Q⌋₊ // (fun _ => True) x})
  let Araw := ((Fin k → Fin ⌊P⌋₊) × (Fin k → Fin ⌊P⌋₊)) ×
    ((Fin s → Fin ⌊Q⌋₊) × (Fin s → Fin ⌊Q⌋₊))
  let raw : Qd → Araw := fun t => ((t.1.1.1, t.1.2.1), (t.2.1.1, t.2.2.1))
  let sF : Finset Qd := Finset.univ.filter
    (fun t : Qd => ∀ j : Fin k, vk34Wq k s d P Q Ψ p (fun _ => True) q t j = 0)
  let tF : Finset Araw := Finset.univ.filter
    (fun a : Araw => VKCountKCond k s ⌊P⌋₊ ⌊Q⌋₊ Ψ q a ∧
      ¬ (p : ℤ) ∣ VKJacFirst k d Ψ (fun i => (((a.1.1 i).val + 1 : ℕ) : ℤ)) *
        VKJacFirst k d Ψ (fun i => (((a.1.2 i).val + 1 : ℕ) : ℤ)))
  have hdvd : ∀ a b : ℤ, (p : ℤ) ∣ a * b → (p : ℤ) ∣ a ∨ (p : ℤ) ∣ b := by
    intro a b h
    rw [Int.natCast_dvd] at h
    rw [Int.natAbs_mul] at h
    rcases (Nat.Prime.dvd_mul hp).mp h with h1 | h1
    · left; rw [Int.natCast_dvd]; exact h1
    · right; rw [Int.natCast_dvd]; exact h1
  have hcond : ∀ (z w : Fin k → Fin ⌊P⌋₊) (x y : Fin s → Fin ⌊Q⌋₊),
      VKCountKCond k s ⌊P⌋₊ ⌊Q⌋₊ Ψ q ((z, w), (x, y)) ↔
        ∀ j : Fin k, vk34W k s q P Q Ψ z w x y j = 0 := by
    intro z w x y
    constructor
    · intro h j
      rw [vk34W_apply_eq]
      exact h j
    · intro h j
      have := h j
      rw [vk34W_apply_eq] at this
      exact this
  have hcard1 : Fintype.card {t : Qd //
      ∀ j : Fin k, vk34Wq k s d P Q Ψ p (fun _ => True) q t j = 0} = sF.card := by
    rw [Fintype.card_subtype]
  have hcard2 : VKS3Count k s d P Q Ψ q p = tF.card := by
    rw [VKS3Count, Fintype.card_subtype]
  have hbij : sF.card = tF.card := by
    refine Finset.card_bij (fun (t : Qd) (_ : t ∈ sF) => raw t) ?_ ?_ ?_
    · intro t ht
      simp only [sF, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      simp only [tF, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · exact (hcond t.1.1.1 t.1.2.1 t.2.1.1 t.2.2.1).mpr (by
          intro j
          have := ht j
          simpa only [vk34Wq, raw] using this)
      · intro hdiv
        rcases hdvd _ _ hdiv with hz | hw
        · exact t.1.1.2 hz
        · exact t.1.2.2 hw
    · intro t1 _ t2 _ h
      have hz : t1.1.1.1 = t2.1.1.1 := congrArg (fun a : Araw => a.1.1) h
      have hw : t1.1.2.1 = t2.1.2.1 := congrArg (fun a : Araw => a.1.2) h
      have hx : t1.2.1.1 = t2.2.1.1 := congrArg (fun a : Araw => a.2.1) h
      have hy : t1.2.2.1 = t2.2.2.1 := congrArg (fun a : Araw => a.2.2) h
      exact Prod.ext (Prod.ext (Subtype.ext hz) (Subtype.ext hw))
        (Prod.ext (Subtype.ext hx) (Subtype.ext hy))
    · intro a ha
      simp only [tF, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      obtain ⟨hcond_a, hndvd_a⟩ := ha
      have hndvd_z : ¬ (p : ℤ) ∣ VKJacFirst k d Ψ (fun i => (((a.1.1 i).val + 1 : ℕ) : ℤ)) := by
        intro hz
        exact hndvd_a (dvd_mul_of_dvd_left hz _)
      have hndvd_w : ¬ (p : ℤ) ∣ VKJacFirst k d Ψ (fun i => (((a.1.2 i).val + 1 : ℕ) : ℤ)) := by
        intro hw
        exact hndvd_a (dvd_mul_of_dvd_right hw _)
      refine ⟨⟨⟨⟨a.1.1, hndvd_z⟩, ⟨a.1.2, hndvd_w⟩⟩,
        ⟨⟨a.2.1, trivial⟩, ⟨a.2.2, trivial⟩⟩⟩, ?_, rfl⟩
      simp only [sF, Finset.mem_filter, Finset.mem_univ, true_and]
      intro j
      have h := (hcond a.1.1 a.1.2 a.2.1 a.2.2).mp hcond_a j
      simpa only [vk34Wq] using h
  rw [hcard1, hcard2, hbij]


/-! ### Fibre decomposition of the solution set -/

private lemma vk34_card_fibre_decomp (k s d : ℕ) (P Q : ℝ) (T : ℤ)
    (Ψ : Fin k → Polynomial ℤ) (q p : ℕ) [NeZero p] (hp : p.Prime)
    (hq : 1 ≤ q) (hΨ : VKPolyType k d T Ψ) (hdk : d ≤ k) :
    Fintype.card {t : (vk34TZ k d P Ψ p × vk34TZ k d P Ψ p) ×
        ({x : Fin s → Fin ⌊Q⌋₊ // (fun _ => True) x} ×
          {x : Fin s → Fin ⌊Q⌋₊ // (fun _ => True) x}) //
        ∀ j : Fin k, vk34Wq k s d P Q Ψ p (fun _ => True) q t j = 0}
      = ∑ w : Fin d → ZMod p,
          Fintype.card {t : (vk34TZ k d P Ψ p × vk34TZ k d P Ψ p) ×
            ({x : Fin s → Fin ⌊Q⌋₊ // (fun x => vk34ρ p x ∈ VKFibre s d w) x} ×
              {x : Fin s → Fin ⌊Q⌋₊ // (fun x => vk34ρ p x ∈ VKFibre s d w) x}) //
            ∀ j : Fin k,
              vk34Wq k s d P Q Ψ p (fun x => vk34ρ p x ∈ VKFibre s d w) q t j = 0} := by
  classical
  let Xtot := {t : (vk34TZ k d P Ψ p × vk34TZ k d P Ψ p) ×
        ({x : Fin s → Fin ⌊Q⌋₊ // (fun _ => True) x} ×
          {x : Fin s → Fin ⌊Q⌋₊ // (fun _ => True) x}) //
        ∀ j : Fin k, vk34Wq k s d P Q Ψ p (fun _ => True) q t j = 0}
  let F : Xtot → (Fin d → ZMod p) :=
    fun t j => ∑ i : Fin s, (vk34ρ p t.1.2.1.1 i) ^ ((j : ℕ) + 1)
  have hstep1 : Fintype.card Xtot =
      ∑ w : Fin d → ZMod p, Fintype.card {x : Xtot // F x = w} := by
    have h := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset Xtot)) (f := F)
      (t := (Finset.univ : Finset (Fin d → ZMod p)))
      (fun x _ => Finset.mem_univ _)
    simp only [Finset.card_univ] at h
    rw [h]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Fintype.card_subtype]
  have hstep2 : ∀ w : Fin d → ZMod p,
      Fintype.card {x : Xtot // F x = w} =
        Fintype.card {t : (vk34TZ k d P Ψ p × vk34TZ k d P Ψ p) ×
          ({x : Fin s → Fin ⌊Q⌋₊ // (fun x => vk34ρ p x ∈ VKFibre s d w) x} ×
            {x : Fin s → Fin ⌊Q⌋₊ // (fun x => vk34ρ p x ∈ VKFibre s d w) x}) //
          ∀ j : Fin k,
            vk34Wq k s d P Q Ψ p (fun x => vk34ρ p x ∈ VKFibre s d w) q t j = 0} := by
    intro w
    refine Fintype.card_congr ?_
    refine
      { toFun := fun x => ?_
        invFun := fun t => ?_
        left_inv := ?_
        right_inv := ?_ }
    · -- toFun
      have hx : vk34ρ p x.1.1.2.1.1 ∈ VKFibre s d w :=
        mem_vk34Fibre.mpr (fun j => congrFun x.2 j)
      have hsf := vk34_same_fibre k s d P Q T Ψ q p hq hΨ hdk
        x.1.1.1.1.1 x.1.1.1.2.1 x.1.1.2.1.1 x.1.1.2.2.1 (fun j => x.1.2 j)
      have hy : vk34ρ p x.1.1.2.2.1 ∈ VKFibre s d w :=
        mem_vk34Fibre.mpr (fun j => (hsf j).symm.trans (congrFun x.2 j))
      refine ⟨⟨x.1.1.1, ⟨⟨x.1.1.2.1.1, hx⟩, ⟨x.1.1.2.2.1, hy⟩⟩⟩, ?_⟩
      intro j
      have h := x.1.2 j
      simpa only [vk34Wq] using h
    · -- invFun
      refine ⟨⟨⟨t.1.1, ⟨⟨t.1.2.1.1, trivial⟩, ⟨t.1.2.2.1, trivial⟩⟩⟩, ?_⟩, ?_⟩
      · intro j
        have h := t.2 j
        simpa only [vk34Wq] using h
      · funext j
        exact mem_vk34Fibre.mp t.1.2.1.2 j
    · -- left_inv
      intro x
      exact Subtype.ext (Subtype.ext
        (Prod.ext rfl (Prod.ext (Subtype.ext rfl) (Subtype.ext rfl))))
    · -- right_inv
      intro t
      exact Subtype.ext
        (Prod.ext rfl (Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)))
  change Fintype.card Xtot = _
  rw [hstep1]
  exact Finset.sum_congr rfl (fun w _ => hstep2 w)

/-! ### Summation identities for fibres and coordinates -/

private lemma vk34_sum_fibre_partition (s d p : ℕ) [NeZero p]
    (f : (Fin s → ZMod p) → ℝ) :
    ∑ w : Fin d → ZMod p, ∑ c ∈ VKFibre s d w, f c = ∑ c : Fin s → ZMod p, f c := by
  classical
  let φ : (Fin s → ZMod p) → (Fin d → ZMod p) :=
    fun c j => ∑ i : Fin s, (c i) ^ ((j : ℕ) + 1)
  have hfib : ∀ w : Fin d → ZMod p,
      VKFibre s d w = Finset.univ.filter (fun c => φ c = w) := by
    intro w
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_vk34Fibre]
    constructor
    · intro h; funext j; exact h j
    · intro h j; exact congrFun h j
  simp_rw [hfib]
  rw [← Finset.sum_fiberwise Finset.univ φ f]

private lemma vk34_sum_coord (s p : ℕ) [NeZero p] (i : Fin s) (f : ZMod p → ℝ) :
    ∑ c : Fin s → ZMod p, f (c i) = (p : ℝ) ^ (s - 1) * ∑ b : ZMod p, f b := by
  classical
  let e : (Fin s → ZMod p) ≃ ZMod p × ({j : Fin s // j ≠ i} → ZMod p) :=
    { toFun := fun c => (c i, fun j => c j.1)
      invFun := fun q j => if h : j = i then q.1 else q.2 ⟨j, h⟩
      left_inv := by
        intro c; funext j
        by_cases h : j = i
        · subst h; simp
        · simp [h]
      right_inv := by
        intro q
        refine Prod.ext ?_ ?_
        · simp
        · funext j
          have hji : j.1 ≠ i := j.2
          simp only [dif_neg hji] }
  have hcard : Fintype.card ({j : Fin s // j ≠ i} → ZMod p) = p ^ (s - 1) := by
    rw [Fintype.card_fun, ZMod.card]
    congr 1
    rw [Fintype.card_subtype]
    have hf : (Finset.univ.filter (fun j : Fin s => j ≠ i)) = Finset.univ.erase i := by
      ext j; simp [eq_comm]
    rw [hf, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  calc ∑ c : Fin s → ZMod p, f (c i)
      = ∑ q : ZMod p × ({j : Fin s // j ≠ i} → ZMod p), f q.1 :=
        Fintype.sum_equiv e (fun c => f (c i)) (fun q => f q.1) (fun c => rfl)
    _ = ∑ b : ZMod p, ∑ g : ({j : Fin s // j ≠ i} → ZMod p), f b :=
        Fintype.sum_prod_type _
    _ = ∑ b : ZMod p, (p : ℝ) ^ (s - 1) * f b := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
        push_cast
        ring
    _ = (p : ℝ) ^ (s - 1) * ∑ b : ZMod p, f b := by
        rw [Finset.mul_sum]


/-! ### The residue-class bijection `u ↦ x = p(u+1) - c - 1` -/

private lemma vk34S4Map_mul_ge (Q : ℝ) (p c : ℕ) (hp : p.Prime) (hc : c < p)
    (u : Fin ⌊(Q + (c : ℝ)) / (p : ℝ)⌋₊) :
    1 ≤ p * (u.val + 1) - c := by
  have h1 : 1 ≤ u.val + 1 := by omega
  have h2 : p ≤ p * (u.val + 1) := by
    simpa using Nat.mul_le_mul_left p h1
  omega

private lemma vk34S4Map_lt (Q : ℝ) (p c : ℕ) (hQ : 0 ≤ Q) (hp : p.Prime) (hc : c < p)
    (u : Fin ⌊(Q + (c : ℝ)) / (p : ℝ)⌋₊) :
    p * (u.val + 1) - c - 1 < ⌊Q⌋₊ := by
  let N : ℕ := ⌊(Q + (c : ℝ)) / (p : ℝ)⌋₊
  have hN : (N : ℝ) ≤ (Q + (c : ℝ)) / (p : ℝ) := Nat.floor_le (by positivity)
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hu1 : (u.val : ℝ) + 1 ≤ (N : ℝ) := by
    have h : (u.val : ℕ) + 1 ≤ N := by have := u.isLt; omega
    exact_mod_cast h
  have hmul : (p : ℝ) * ((u.val : ℝ) + 1) ≤ Q + (c : ℝ) := by
    calc (p : ℝ) * ((u.val : ℝ) + 1) ≤ (p : ℝ) * (N : ℝ) :=
          mul_le_mul_of_nonneg_left hu1 hpR.le
      _ ≤ Q + (c : ℝ) := by
          have h := mul_le_mul_of_nonneg_left hN hpR.le
          rwa [mul_div_cancel₀ _ hpR.ne'] at h
  have hc_le : c ≤ p * (u.val + 1) := by
    have h := vk34S4Map_mul_ge Q p c hp hc u
    omega
  have hm_le : p * (u.val + 1) - c ≤ ⌊Q⌋₊ := by
    apply Nat.le_floor
    have hcast : ((p * (u.val + 1) - c : ℕ) : ℝ) =
        (p : ℝ) * ((u.val : ℝ) + 1) - (c : ℝ) := by
      rw [Nat.cast_sub hc_le]
      push_cast
      ring
    rw [hcast]
    linarith
  have hm_pos := vk34S4Map_mul_ge Q p c hp hc u
  omega

private def vk34S4Map (Q : ℝ) (p c : ℕ) (hQ : 0 ≤ Q) (hp : p.Prime) (hc : c < p)
    (u : Fin ⌊(Q + (c : ℝ)) / (p : ℝ)⌋₊) : Fin ⌊Q⌋₊ :=
  ⟨p * (u.val + 1) - c - 1, vk34S4Map_lt Q p c hQ hp hc u⟩

private lemma vk34S4Map_val (Q : ℝ) (p c : ℕ) (hQ : 0 ≤ Q) (hp : p.Prime) (hc : c < p)
    (u : Fin ⌊(Q + (c : ℝ)) / (p : ℝ)⌋₊) :
    (vk34S4Map Q p c hQ hp hc u).val = p * (u.val + 1) - c - 1 := rfl

private lemma vk34S4Map_val_add_one (Q : ℝ) (p c : ℕ) (hQ : 0 ≤ Q) (hp : p.Prime) (hc : c < p)
    (u : Fin ⌊(Q + (c : ℝ)) / (p : ℝ)⌋₊) :
    (vk34S4Map Q p c hQ hp hc u).val + 1 = p * (u.val + 1) - c := by
  rw [vk34S4Map_val]
  have := vk34S4Map_mul_ge Q p c hp hc u
  omega

private lemma vk34S4Map_rho (Q : ℝ) (p c : ℕ) (hQ : 0 ≤ Q) (hp : p.Prime) (hc : c < p)
    (u : Fin ⌊(Q + (c : ℝ)) / (p : ℝ)⌋₊) :
    (((vk34S4Map Q p c hQ hp hc u).val + 1 : ℕ) : ZMod p) = -(c : ZMod p) := by
  rw [vk34S4Map_val_add_one]
  have hc_le : c ≤ p * (u.val + 1) := by
    have := vk34S4Map_mul_ge Q p c hp hc u
    omega
  rw [Nat.cast_sub hc_le]
  have hpc : ((p * (u.val + 1) : ℕ) : ZMod p) = 0 := by
    rw [ZMod.natCast_zmod_eq_zero_iff_dvd]
    exact dvd_mul_right p (u.val + 1)
  rw [hpc]
  simp

/-! The inverse map, from a coordinate of class `-c` back to `Fin ⌊(Q+c)/p⌋`. -/

private lemma vk34S4Inv_dvd (Q : ℝ) (p c : ℕ) (hp : p.Prime) (hc : c < p)
    (u : {u : Fin ⌊Q⌋₊ // (((u.val + 1 : ℕ)) : ZMod p) = -(c : ZMod p)}) :
    p ∣ u.1.val + 1 + c := by
  rw [← ZMod.natCast_zmod_eq_zero_iff_dvd]
  have h : ((u.1.val + 1 + c : ℕ) : ZMod p) =
      ((u.1.val + 1 : ℕ) : ZMod p) + (c : ZMod p) := by
    push_cast
    ring
  rw [h, u.2]
  simp

private lemma vk34S4Inv_mul (Q : ℝ) (p c : ℕ) (hp : p.Prime) (hc : c < p)
    (u : {u : Fin ⌊Q⌋₊ // (((u.val + 1 : ℕ)) : ZMod p) = -(c : ZMod p)}) :
    p * ((u.1.val + 1 + c) / p) = u.1.val + 1 + c := by
  have hdvd := vk34S4Inv_dvd Q p c hp hc u
  rw [mul_comm]
  exact Nat.div_mul_cancel hdvd

private lemma vk34S4Inv_pos (Q : ℝ) (p c : ℕ) (hp : p.Prime) (hc : c < p)
    (u : {u : Fin ⌊Q⌋₊ // (((u.val + 1 : ℕ)) : ZMod p) = -(c : ZMod p)}) :
    1 ≤ (u.1.val + 1 + c) / p := by
  have hmul := vk34S4Inv_mul Q p c hp hc u
  have h1 : 1 ≤ u.1.val + 1 + c := by omega
  by_contra h0
  push_neg at h0
  have hzero : (u.1.val + 1 + c) / p = 0 := Nat.lt_one_iff.mp h0
  rw [hzero, mul_zero] at hmul
  omega

private lemma vk34S4Inv_le (Q : ℝ) (p c : ℕ) (hQ : 0 ≤ Q) (hp : p.Prime) (hc : c < p)
    (u : {u : Fin ⌊Q⌋₊ // (((u.val + 1 : ℕ)) : ZMod p) = -(c : ZMod p)}) :
    (u.1.val + 1 + c) / p ≤ ⌊(Q + (c : ℝ)) / (p : ℝ)⌋₊ := by
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hdvd := vk34S4Inv_dvd Q p c hp hc u
  have hfle : ((⌊Q⌋₊ : ℕ) : ℝ) ≤ Q := Nat.floor_le hQ
  have hu_lt : u.1.val + 1 ≤ ⌊Q⌋₊ := by have := u.1.isLt; omega
  have hle : ((u.1.val + 1 + c : ℕ) : ℝ) ≤ Q + (c : ℝ) := by
    have h1 : ((u.1.val + 1 : ℕ) : ℝ) ≤ (⌊Q⌋₊ : ℝ) := by exact_mod_cast hu_lt
    have h1' : (u.1.val : ℝ) + 1 ≤ (⌊Q⌋₊ : ℝ) := by push_cast at h1; exact h1
    push_cast
    linarith
  apply Nat.le_floor
  have hcast : (((u.1.val + 1 + c) / p : ℕ) : ℝ) = ((u.1.val + 1 + c : ℕ) : ℝ) / (p : ℝ) := by
    rw [Nat.cast_div hdvd (by exact_mod_cast hp.ne_zero)]
  rw [hcast]
  exact div_le_div_of_nonneg_right hle hpR.le

private def vk34S4Inv (Q : ℝ) (p c : ℕ) (hQ : 0 ≤ Q) (hp : p.Prime) (hc : c < p)
    (u : {u : Fin ⌊Q⌋₊ // (((u.val + 1 : ℕ)) : ZMod p) = -(c : ZMod p)}) :
    Fin ⌊(Q + (c : ℝ)) / (p : ℝ)⌋₊ :=
  ⟨(u.1.val + 1 + c) / p - 1,
    lt_of_lt_of_le (by have := vk34S4Inv_pos Q p c hp hc u; omega)
      (vk34S4Inv_le Q p c hQ hp hc u)⟩

private lemma vk34S4Inv_val (Q : ℝ) (p c : ℕ) (hQ : 0 ≤ Q) (hp : p.Prime) (hc : c < p)
    (u : {u : Fin ⌊Q⌋₊ // (((u.val + 1 : ℕ)) : ZMod p) = -(c : ZMod p)}) :
    (vk34S4Inv Q p c hQ hp hc u).val = (u.1.val + 1 + c) / p - 1 := rfl

private lemma vk34S4Map_inv (Q : ℝ) (p c : ℕ) (hQ : 0 ≤ Q) (hp : p.Prime) (hc : c < p)
    (u : {u : Fin ⌊Q⌋₊ // (((u.val + 1 : ℕ)) : ZMod p) = -(c : ZMod p)}) :
    vk34S4Map Q p c hQ hp hc (vk34S4Inv Q p c hQ hp hc u) = (u.1 : Fin ⌊Q⌋₊) := by
  apply Fin.ext
  have h1 := vk34S4Map_val_add_one Q p c hQ hp hc (vk34S4Inv Q p c hQ hp hc u)
  have h2 := vk34S4Inv_val Q p c hQ hp hc u
  have h3 := vk34S4Inv_mul Q p c hp hc u
  have h4 := vk34S4Inv_pos Q p c hp hc u
  have hk : (vk34S4Inv Q p c hQ hp hc u).val + 1 = (u.1.val + 1 + c) / p := by
    rw [h2]; omega
  rw [hk, h3] at h1
  omega

private lemma vk34S4Inv_map (Q : ℝ) (p c : ℕ) (hQ : 0 ≤ Q) (hp : p.Prime) (hc : c < p)
    (u : Fin ⌊(Q + (c : ℝ)) / (p : ℝ)⌋₊) :
    vk34S4Inv Q p c hQ hp hc
      ⟨vk34S4Map Q p c hQ hp hc u, vk34S4Map_rho Q p c hQ hp hc u⟩ = u := by
  apply Fin.ext
  have hx := vk34S4Map_val_add_one Q p c hQ hp hc u
  have hsum : (vk34S4Map Q p c hQ hp hc u).val + 1 + c = p * (u.val + 1) := by omega
  show ((vk34S4Map Q p c hQ hp hc u).val + 1 + c) / p - 1 = u.val
  rw [hsum, Nat.mul_div_right _ hp.pos]
  omega

private def vk34S4Equiv (Q : ℝ) (p c : ℕ) (hQ : 0 ≤ Q) (hp : p.Prime) (hc : c < p) :
    Fin ⌊(Q + (c : ℝ)) / (p : ℝ)⌋₊ ≃
      {u : Fin ⌊Q⌋₊ // (((u.val + 1 : ℕ)) : ZMod p) = -(c : ZMod p)} :=
  { toFun := fun u => ⟨vk34S4Map Q p c hQ hp hc u, vk34S4Map_rho Q p c hQ hp hc u⟩
    invFun := fun u => vk34S4Inv Q p c hQ hp hc u
    left_inv := fun u => vk34S4Inv_map Q p c hQ hp hc u
    right_inv := fun u => Subtype.ext (vk34S4Map_inv Q p c hQ hp hc u) }


/-! ### Collapse of a single residue class to `S_4(c,p)` -/

private lemma vk34_g_single (M k s q p : ℕ) [NeZero M] [NeZero p] (Q : ℝ) (b : ZMod p)
    (α : Fin k → ZMod M) :
    vk34g M k s q Q (fun x => vk34ρ p x = (fun _ : Fin s => b)) α =
      (vk34G M k q p Q b α) ^ s := by
  classical
  letI d1 : DecidablePred (fun x : Fin s → Fin ⌊Q⌋₊ => vk34ρ p x = (fun _ : Fin s => b)) :=
    fun x => Classical.propDecidable _
  let e : {x : Fin s → Fin ⌊Q⌋₊ // vk34ρ p x = (fun _ : Fin s => b)} ≃
      {x : Fin s → Fin ⌊Q⌋₊ // ∀ i, vk34ρ p x i = b} :=
    { toFun := fun x => ⟨x.1, fun i => congrFun x.2 i⟩
      invFun := fun x => ⟨x.1, funext x.2⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun x => Subtype.ext rfl }
  have hL : vk34g M k s q Q (fun x => vk34ρ p x = (fun _ : Fin s => b)) α =
      ∑ x : {x : Fin s → Fin ⌊Q⌋₊ // ∀ i, vk34ρ p x i = b},
        vkVecChar M α (∑ i : Fin s, vk34U k q Q (x.1 i)) := by
    simp only [vk34g]
    exact Fintype.sum_equiv e
      (fun x : {x : Fin s → Fin ⌊Q⌋₊ // vk34ρ p x = (fun _ : Fin s => b)} =>
        vkVecChar M α (∑ i : Fin s, vk34U k q Q (x.1 i)))
      (fun x : {x : Fin s → Fin ⌊Q⌋₊ // ∀ i, vk34ρ p x i = b} =>
        vkVecChar M α (∑ i : Fin s, vk34U k q Q (x.1 i)))
      (fun x => rfl)
  have h := vk34_sum_fibre_map M k s q p Q (fun _ : Fin s => b) α
  have h' : (∑ x : {x : Fin s → Fin ⌊Q⌋₊ // ∀ i, vk34ρ p x i = b},
      vkVecChar M α (∑ i : Fin s, vk34U k q Q (x.1 i))) =
      ∏ i : Fin s, vk34G M k q p Q b α := by
    simpa only [vk34ρ] using h
  rw [hL, h', Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma vk34_card_single (k s d : ℕ) (P Q : ℝ) (T : ℤ)
    (Ψ : Fin k → Polynomial ℤ) (q p c : ℕ) [NeZero p] (hp : p.Prime) (hQ : 0 ≤ Q)
    (hc : c < p) :
    Fintype.card {t : (vk34TZ k d P Ψ p × vk34TZ k d P Ψ p) ×
        ({x : Fin s → Fin ⌊Q⌋₊ //
            (fun x => vk34ρ p x = (fun _ : Fin s => -(c : ZMod p))) x} ×
          {x : Fin s → Fin ⌊Q⌋₊ //
            (fun x => vk34ρ p x = (fun _ : Fin s => -(c : ZMod p))) x}) //
        ∀ j : Fin k,
          vk34Wq k s d P Q Ψ p
            (fun x => vk34ρ p x = (fun _ : Fin s => -(c : ZMod p))) q t j = 0}
      = VKS4Count k s d P Q Ψ q p c := by
  classical
  let N : ℕ := ⌊(Q + (c : ℝ)) / (p : ℝ)⌋₊
  let b : ZMod p := -(c : ZMod p)
  let eQ : Fin N ≃ {u : Fin ⌊Q⌋₊ // (((u.val + 1 : ℕ)) : ZMod p) = -(c : ZMod p)} :=
    vk34S4Equiv Q p c hQ hp hc
  let eX : {x : Fin s → Fin ⌊Q⌋₊ // vk34ρ p x = (fun _ : Fin s => b)} ≃ (Fin s → Fin N) :=
    { toFun := fun x i => eQ.symm ⟨x.1 i, by
        have hi := congrFun x.2 i
        simpa only [vk34ρ, b] using hi⟩
      invFun := fun u => ⟨fun i => (eQ (u i)).1, funext (fun i => by
        have hi := (eQ (u i)).2
        simpa only [vk34ρ, b] using hi)⟩
      left_inv := by
        intro x
        apply Subtype.ext
        funext i
        have h := congrArg Subtype.val (eQ.apply_symm_apply
          (⟨x.1 i, by have hi := congrFun x.2 i; simpa only [vk34ρ, b] using hi⟩ :
            {u : Fin ⌊Q⌋₊ // (((u.val + 1 : ℕ)) : ZMod p) = -(c : ZMod p)}))
        exact h
      right_inv := by
        intro u
        funext i
        exact eQ.symm_apply_apply (u i) }
  have hdvd : ∀ a b' : ℤ, (p : ℤ) ∣ a * b' → (p : ℤ) ∣ a ∨ (p : ℤ) ∣ b' := by
    intro a b' h
    rw [Int.natCast_dvd] at h
    rw [Int.natAbs_mul] at h
    rcases (Nat.Prime.dvd_mul hp).mp h with h1 | h1
    · left; rw [Int.natCast_dvd]; exact h1
    · right; rw [Int.natCast_dvd]; exact h1
  have hcard : Fintype.card {t : (vk34TZ k d P Ψ p × vk34TZ k d P Ψ p) ×
        ({x : Fin s → Fin ⌊Q⌋₊ // vk34ρ p x = (fun _ : Fin s => b)} ×
          {x : Fin s → Fin ⌊Q⌋₊ // vk34ρ p x = (fun _ : Fin s => b)}) //
        ∀ j : Fin k,
          vk34Wq k s d P Q Ψ p (fun x => vk34ρ p x = (fun _ : Fin s => b)) q t j = 0}
      = Fintype.card {a : ((Fin k → Fin ⌊P⌋₊) × (Fin k → Fin ⌊P⌋₊)) ×
          ((Fin s → Fin N) × (Fin s → Fin N)) //
          VKS4Cond k s d P Ψ q p c (N := N) a} := by
    refine Fintype.card_congr ?_
    refine
      { toFun := ?_
        invFun := ?_
        left_inv := ?_
        right_inv := ?_ }
    · -- toFun
      intro t
      refine ⟨((t.1.1.1.1, t.1.1.2.1), (eX t.1.2.1, eX t.1.2.2)), ?_⟩
      have hxeq : ∀ i : Fin s, vk34S4Map Q p c hQ hp hc (eX t.1.2.1 i) = t.1.2.1.1 i := by
        intro i
        let y : {u : Fin ⌊Q⌋₊ // (((u.val + 1 : ℕ)) : ZMod p) = -(c : ZMod p)} :=
          ⟨t.1.2.1.1 i, by have hi := congrFun t.1.2.1.2 i; simpa only [vk34ρ, b] using hi⟩
        have h := congrArg Subtype.val (eQ.apply_symm_apply y)
        exact h
      have hyeq : ∀ i : Fin s, vk34S4Map Q p c hQ hp hc (eX t.1.2.2 i) = t.1.2.2.1 i := by
        intro i
        let y : {u : Fin ⌊Q⌋₊ // (((u.val + 1 : ℕ)) : ZMod p) = -(c : ZMod p)} :=
          ⟨t.1.2.2.1 i, by have hi := congrFun t.1.2.2.2 i; simpa only [vk34ρ, b] using hi⟩
        have h := congrArg Subtype.val (eQ.apply_symm_apply y)
        exact h
      have hxi : ∀ i : Fin s, (((t.1.2.1.1 i).val + 1 : ℕ) : ℤ) =
          (p : ℤ) * (((eX t.1.2.1 i).val + 1 : ℕ) : ℤ) - (c : ℤ) := by
        intro i
        have hval : (t.1.2.1.1 i).val + 1 = p * ((eX t.1.2.1 i).val + 1) - c := by
          rw [← hxeq i]
          exact vk34S4Map_val_add_one Q p c hQ hp hc (eX t.1.2.1 i)
        rw [hval]
        have hc_le : c ≤ p * ((eX t.1.2.1 i).val + 1) := by
          have := vk34S4Map_mul_ge Q p c hp hc (eX t.1.2.1 i); omega
        rw [Nat.cast_sub hc_le]
        push_cast
        ring
      have hyi : ∀ i : Fin s, (((t.1.2.2.1 i).val + 1 : ℕ) : ℤ) =
          (p : ℤ) * (((eX t.1.2.2 i).val + 1 : ℕ) : ℤ) - (c : ℤ) := by
        intro i
        have hval : (t.1.2.2.1 i).val + 1 = p * ((eX t.1.2.2 i).val + 1) - c := by
          rw [← hyeq i]
          exact vk34S4Map_val_add_one Q p c hQ hp hc (eX t.1.2.2 i)
        rw [hval]
        have hc_le : c ≤ p * ((eX t.1.2.2 i).val + 1) := by
          have := vk34S4Map_mul_ge Q p c hp hc (eX t.1.2.2 i); omega
        rw [Nat.cast_sub hc_le]
        push_cast
        ring
      refine ⟨?_, ?_⟩
      · intro hdiv
        rcases hdvd _ _ hdiv with hz | hw
        · exact t.1.1.1.2 hz
        · exact t.1.1.2.2 hw
      · intro j
        have hW := t.2 j
        have hW' : (∑ i : Fin k, ((Ψ j).eval (((t.1.1.1.1 i).val + 1 : ℕ) : ℤ) -
              (Ψ j).eval (((t.1.1.2.1 i).val + 1 : ℕ) : ℤ))) +
            (q : ℤ) ^ (j.val + 1) *
              (∑ i : Fin s, ((((t.1.2.1.1 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1) -
                             (((t.1.2.2.1 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1))) = 0 := by
          have h := hW
          simp only [vk34Wq] at h
          rw [vk34W_apply_eq] at h
          exact h
        show (∑ i : Fin k, ((Ψ j).eval (((t.1.1.1.1 i).val + 1 : ℕ) : ℤ) -
              (Ψ j).eval (((t.1.1.2.1 i).val + 1 : ℕ) : ℤ))) +
            (q : ℤ) ^ (j.val + 1) *
              (∑ i : Fin s,
                ((((p : ℤ) * ((((eX t.1.2.1) i).val + 1 : ℕ) : ℤ) - (c : ℤ)) ^ (j.val + 1)) -
                 (((p : ℤ) * ((((eX t.1.2.2) i).val + 1 : ℕ) : ℤ) - (c : ℤ)) ^ (j.val + 1)))) = 0
        have hEq : (∑ i : Fin s,
            ((((p : ℤ) * ((((eX t.1.2.1) i).val + 1 : ℕ) : ℤ) - (c : ℤ)) ^ (j.val + 1)) -
             (((p : ℤ) * ((((eX t.1.2.2) i).val + 1 : ℕ) : ℤ) - (c : ℤ)) ^ (j.val + 1)))) =
            (∑ i : Fin s, ((((t.1.2.1.1 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1) -
                             (((t.1.2.2.1 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1))) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← hxi i, ← hyi i]
        rw [hEq]
        exact hW'
    · -- invFun
      intro a
      have hJz : ¬ (p : ℤ) ∣ VKJacFirst k d Ψ
          (fun i => (((a.1.1.1 i).val + 1 : ℕ) : ℤ)) := by
        intro hz
        exact a.2.1 (dvd_mul_of_dvd_left hz _)
      have hJw : ¬ (p : ℤ) ∣ VKJacFirst k d Ψ
          (fun i => (((a.1.1.2 i).val + 1 : ℕ) : ℤ)) := by
        intro hw
        exact a.2.1 (dvd_mul_of_dvd_right hw _)
      refine ⟨((⟨a.1.1.1, hJz⟩, ⟨a.1.1.2, hJw⟩),
        (eX.symm a.1.2.1, eX.symm a.1.2.2)), ?_⟩
      have hxval : ∀ i : Fin s, ((eX.symm a.1.2.1).1 i).val + 1 =
          p * ((a.1.2.1 i).val + 1) - c := by
        intro i
        have h1 : ((eX.symm a.1.2.1).1 i) = vk34S4Map Q p c hQ hp hc (a.1.2.1 i) := rfl
        rw [h1]
        exact vk34S4Map_val_add_one Q p c hQ hp hc (a.1.2.1 i)
      have hxi : ∀ i : Fin s, ((((eX.symm a.1.2.1).1 i).val + 1 : ℕ) : ℤ) =
          (p : ℤ) * (((a.1.2.1 i).val + 1 : ℕ) : ℤ) - (c : ℤ) := by
        intro i
        rw [hxval i]
        have hc_le : c ≤ p * ((a.1.2.1 i).val + 1) := by
          have := vk34S4Map_mul_ge Q p c hp hc (a.1.2.1 i); omega
        rw [Nat.cast_sub hc_le]
        push_cast
        ring
      have hyval : ∀ i : Fin s, ((eX.symm a.1.2.2).1 i).val + 1 =
          p * ((a.1.2.2 i).val + 1) - c := by
        intro i
        have h1 : ((eX.symm a.1.2.2).1 i) = vk34S4Map Q p c hQ hp hc (a.1.2.2 i) := rfl
        rw [h1]
        exact vk34S4Map_val_add_one Q p c hQ hp hc (a.1.2.2 i)
      have hyi : ∀ i : Fin s, ((((eX.symm a.1.2.2).1 i).val + 1 : ℕ) : ℤ) =
          (p : ℤ) * (((a.1.2.2 i).val + 1 : ℕ) : ℤ) - (c : ℤ) := by
        intro i
        rw [hyval i]
        have hc_le : c ≤ p * ((a.1.2.2 i).val + 1) := by
          have := vk34S4Map_mul_ge Q p c hp hc (a.1.2.2 i); omega
        rw [Nat.cast_sub hc_le]
        push_cast
        ring
      intro j
      have hC := a.2.2 j
      have hC' : (∑ i : Fin k, ((Ψ j).eval (((a.1.1.1 i).val + 1 : ℕ) : ℤ) -
            (Ψ j).eval (((a.1.1.2 i).val + 1 : ℕ) : ℤ))) +
          (q : ℤ) ^ (j.val + 1) *
            (∑ i : Fin s,
              ((((p : ℤ) * (((a.1.2.1 i).val + 1 : ℕ) : ℤ) - (c : ℤ)) ^ (j.val + 1)) -
               (((p : ℤ) * (((a.1.2.2 i).val + 1 : ℕ) : ℤ) - (c : ℤ)) ^ (j.val + 1)))) = 0 := hC
      simp only [vk34Wq]
      rw [vk34W_apply_eq]
      rw [← hC']
      congr 1
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hxi i, hyi i]
    · -- left_inv
      intro t
      apply Subtype.ext
      refine Prod.ext (Prod.ext rfl rfl) (Prod.ext ?_ ?_)
      · apply Subtype.ext
        funext i
        have h := congrArg Subtype.val (eX.left_inv t.1.2.1)
        exact congrFun h i
      · apply Subtype.ext
        funext i
        have h := congrArg Subtype.val (eX.left_inv t.1.2.2)
        exact congrFun h i
    · -- right_inv
      intro a
      apply Subtype.ext
      refine Prod.ext (Prod.ext rfl rfl) (Prod.ext ?_ ?_)
      · funext i
        exact congrFun (eX.right_inv a.1.2.1) i
      · funext i
        exact congrFun (eX.right_inv a.1.2.2) i
  rw [hcard]
  rfl


/-! ### Pointwise bounds for the fibre sums (Cauchy–Schwarz and AM–GM) -/

private lemma vk34_g_fibre (M k s q d p : ℕ) [NeZero M] [NeZero p] (Q : ℝ)
    (w : Fin d → ZMod p) (α : Fin k → ZMod M) :
    vk34g M k s q Q (fun x => vk34ρ p x ∈ VKFibre s d w) α
      = ∑ c ∈ VKFibre s d w, ∏ i : Fin s, vk34G M k q p Q (c i) α := by
  classical
  rw [← vk34_g_Xc M k s q p Q (VKFibre s d w) α]
  simp only [vk34g]
  apply Finset.sum_congr
  · apply Finset.ext
    intro x
    simp only [Finset.mem_univ]
  · intro x _
    rfl

private lemma vk34_fibre_bound (M k s q d p : ℕ) [NeZero M] [NeZero p] (Q : ℝ)
    (hp : p.Prime) (hd : d < p) (hds : d + 1 ≤ s)
    (w : Fin d → ZMod p) (α : Fin k → ZMod M) :
    ‖vk34g M k s q Q (fun x => vk34ρ p x ∈ VKFibre s d w) α‖ ^ 2
      ≤ (Nat.factorial d : ℝ) * (p : ℝ) ^ (s - d) * (1 / (s : ℝ)) *
          ∑ c ∈ VKFibre s d w, ∑ i : Fin s, ‖vk34G M k q p Q (c i) α‖ ^ (2 * s) := by
  classical
  have hsd : d ≤ s := by omega
  have hs0 : 0 < s := by omega
  have hsR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs0
  have hcard : ((VKFibre s d w).card : ℝ) ≤ (Nat.factorial d : ℝ) * (p : ℝ) ^ (s - d) := by
    exact_mod_cast vkFibre_card s d p hp hd hsd w
  set C : Finset (Fin s → ZMod p) := VKFibre s d w
  set hfun : (Fin s → ZMod p) → ℂ := fun c => ∏ i : Fin s, vk34G M k q p Q (c i) α
  have hcs : ‖∑ c ∈ C, hfun c‖ ^ 2 ≤ (C.card : ℝ) * ∑ c ∈ C, ‖hfun c‖ ^ 2 := by
    have h1 : ‖∑ c ∈ C, hfun c‖ ≤ ∑ c ∈ C, ‖hfun c‖ := norm_sum_le _ _
    have h2 : (∑ c ∈ C, ‖hfun c‖) ^ 2 ≤
        (∑ c ∈ C, (1 : ℝ) ^ 2) * ∑ c ∈ C, ‖hfun c‖ ^ 2 := by
      have := Finset.sum_mul_sq_le_sq_mul_sq C (fun _ : Fin s → ZMod p => (1 : ℝ))
        (fun c => ‖hfun c‖)
      simpa only [one_mul] using this
    have h3 : (∑ c ∈ C, (1 : ℝ) ^ 2) = (C.card : ℝ) := by simp
    rw [h3] at h2
    calc ‖∑ c ∈ C, hfun c‖ ^ 2 ≤ (∑ c ∈ C, ‖hfun c‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ (C.card : ℝ) * ∑ c ∈ C, ‖hfun c‖ ^ 2 := h2
  have hnorm : ∀ c : Fin s → ZMod p, ‖hfun c‖ ^ 2 =
      ∏ i : Fin s, ‖vk34G M k q p Q (c i) α‖ ^ 2 := by
    intro c
    dsimp [hfun]
    rw [Complex.abs_prod]
    rw [Finset.prod_pow]
  have hamgm : ∀ c ∈ C, ‖hfun c‖ ^ 2 ≤
      (1 / (s : ℝ)) * ∑ i : Fin s, ‖vk34G M k q p Q (c i) α‖ ^ (2 * s) := by
    intro c _
    rw [hnorm c]
    have h := vk_amgm_complex s (fun i => vk34G M k q p Q (c i) α) hs0
    have h' : (∏ i : Fin s, Complex.abs (vk34G M k q p Q (c i) α) ^ 2) ≤
        (∑ i : Fin s, Complex.abs (vk34G M k q p Q (c i) α) ^ (2 * s)) / (s : ℝ) := h
    have h'' : (∏ i : Fin s, ‖vk34G M k q p Q (c i) α‖ ^ 2) ≤
        (∑ i : Fin s, ‖vk34G M k q p Q (c i) α‖ ^ (2 * s)) / (s : ℝ) := by
      simpa only [Complex.norm_eq_abs] using h'
    calc (∏ i : Fin s, ‖vk34G M k q p Q (c i) α‖ ^ 2)
        ≤ (∑ i : Fin s, ‖vk34G M k q p Q (c i) α‖ ^ (2 * s)) / (s : ℝ) := h''
      _ = (1 / (s : ℝ)) * ∑ i : Fin s, ‖vk34G M k q p Q (c i) α‖ ^ (2 * s) := by
          rw [one_div, div_eq_inv_mul]
  calc ‖vk34g M k s q Q (fun x => vk34ρ p x ∈ VKFibre s d w) α‖ ^ 2
      = ‖∑ c ∈ C, hfun c‖ ^ 2 := by rw [vk34_g_fibre]
    _ ≤ (C.card : ℝ) * ∑ c ∈ C, ‖hfun c‖ ^ 2 := hcs
    _ ≤ (Nat.factorial d : ℝ) * (p : ℝ) ^ (s - d) * ∑ c ∈ C, ‖hfun c‖ ^ 2 := by
        exact mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun c _ => sq_nonneg _)
    _ ≤ (Nat.factorial d : ℝ) * (p : ℝ) ^ (s - d) *
          ∑ c ∈ C, ((1 / (s : ℝ)) *
            ∑ i : Fin s, ‖vk34G M k q p Q (c i) α‖ ^ (2 * s)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Finset.sum_le_sum fun c hc => hamgm c hc
    _ = (Nat.factorial d : ℝ) * (p : ℝ) ^ (s - d) * (1 / (s : ℝ)) *
          ∑ c ∈ C, ∑ i : Fin s, ‖vk34G M k q p Q (c i) α‖ ^ (2 * s) := by
        rw [← Finset.mul_sum]
        ring

private lemma vk34_sum_g_bound (M k s q d p : ℕ) [NeZero M] [NeZero p] (Q : ℝ)
    (hp : p.Prime) (hd : d < p) (hds : d + 1 ≤ s) (α : Fin k → ZMod M) :
    ∑ w : Fin d → ZMod p,
        ‖vk34g M k s q Q (fun x => vk34ρ p x ∈ VKFibre s d w) α‖ ^ 2
      ≤ (Nat.factorial d : ℝ) * (p : ℝ) ^ (2 * s - d - 1) *
          ∑ b : ZMod p, ‖vk34G M k q p Q b α‖ ^ (2 * s) := by
  classical
  have hs0 : 0 < s := by omega
  have hsR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs0
  have hsd : d ≤ s := by omega
  set P1 : ℝ := (Nat.factorial d : ℝ) * (p : ℝ) ^ (s - d)
  set Qsum : (Fin s → ZMod p) → ℝ :=
    fun c => ∑ i : Fin s, ‖vk34G M k q p Q (c i) α‖ ^ (2 * s)
  calc ∑ w : Fin d → ZMod p,
        ‖vk34g M k s q Q (fun x => vk34ρ p x ∈ VKFibre s d w) α‖ ^ 2
      ≤ ∑ w : Fin d → ZMod p,
          P1 * (1 / (s : ℝ)) * ∑ c ∈ VKFibre s d w, Qsum c := by
        refine Finset.sum_le_sum fun w _ => ?_
        exact vk34_fibre_bound M k s q d p Q hp hd hds w α
    _ = P1 * (1 / (s : ℝ)) *
          ∑ w : Fin d → ZMod p, ∑ c ∈ VKFibre s d w, Qsum c := by
        rw [← Finset.mul_sum]
    _ = P1 * (1 / (s : ℝ)) * ∑ c : Fin s → ZMod p, Qsum c := by
        rw [vk34_sum_fibre_partition s d p Qsum]
    _ = P1 * (1 / (s : ℝ)) * ∑ i : Fin s, ∑ c : Fin s → ZMod p,
            ‖vk34G M k q p Q (c i) α‖ ^ (2 * s) := by
        congr 1
        dsimp [Qsum]
        rw [Finset.sum_comm]
    _ = P1 * (1 / (s : ℝ)) * ∑ i : Fin s,
            ((p : ℝ) ^ (s - 1) * ∑ b : ZMod p, ‖vk34G M k q p Q b α‖ ^ (2 * s)) := by
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        exact vk34_sum_coord s p i (fun b => ‖vk34G M k q p Q b α‖ ^ (2 * s))
    _ = P1 * (1 / (s : ℝ)) *
            ((s : ℝ) * ((p : ℝ) ^ (s - 1) *
              ∑ b : ZMod p, ‖vk34G M k q p Q b α‖ ^ (2 * s))) := by
        congr 1
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = (Nat.factorial d : ℝ) * (p : ℝ) ^ (2 * s - d - 1) *
          ∑ b : ZMod p, ‖vk34G M k q p Q b α‖ ^ (2 * s) := by
        set X : ℝ := ∑ b : ZMod p, ‖vk34G M k q p Q b α‖ ^ (2 * s)
        have hpow : (p : ℝ) ^ (s - d) * (p : ℝ) ^ (s - 1) =
            (p : ℝ) ^ (2 * s - d - 1) := by
          rw [← pow_add]
          congr 1
          omega
        have hcancel : (1 / (s : ℝ)) * ((s : ℝ) * ((p : ℝ) ^ (s - 1) * X)) =
            (p : ℝ) ^ (s - 1) * X := by
          field_simp
        dsimp [P1]
        have hreassoc : (Nat.factorial d : ℝ) * (p : ℝ) ^ (s - d) * (1 / (s : ℝ)) *
            ((s : ℝ) * ((p : ℝ) ^ (s - 1) * X)) =
            ((Nat.factorial d : ℝ) * (p : ℝ) ^ (s - d)) *
              ((1 / (s : ℝ)) * ((s : ℝ) * ((p : ℝ) ^ (s - 1) * X))) := by
          ring
        rw [hreassoc, hcancel]
        calc ((Nat.factorial d : ℝ) * (p : ℝ) ^ (s - d)) * ((p : ℝ) ^ (s - 1) * X)
            = (Nat.factorial d : ℝ) * ((p : ℝ) ^ (s - d) * (p : ℝ) ^ (s - 1)) * X := by
                ring
          _ = (Nat.factorial d : ℝ) * (p : ℝ) ^ (2 * s - d - 1) * X := by rw [hpow]


/-! ### Main theorem: Ford Lemma 3.2, step 3 (`S_3(p) ≤ d! p^{2s-d} max_c S_4(c,p)`) -/

/-- Ford Lemma 3.2, step 3 (`S_3 → S_4`, Newton identities and AM–GM). -/
def VKS3ToS4Statement : Prop :=
  ∀ (k s d : ℕ) (P Q : ℝ) (T : ℤ) (Ψ : Fin k → Polynomial ℤ) (q p : ℕ),
    d + 1 ≤ s → d ≤ k → d < p → p.Prime → 0 ≤ P → 0 ≤ Q → 1 ≤ q →
    VKPolyType k d T Ψ →
    VKS3Count k s d P Q Ψ q p ≤
      Nat.factorial d * p ^ (2 * s - d) *
        ((Finset.range p).sup (fun c => VKS4Count k s d P Q Ψ q p c))

theorem vk_lemma32_s3_to_s4 : VKS3ToS4Statement := by
  intro k s d P Q T Ψ q p hds hdk hdp hp hP hQ hq hΨ
  classical
  haveI hpnz : NeZero p := ⟨hp.ne_zero⟩
  let M : ℕ := vk34M k s q P Q Ψ
  have hMpos : 0 < M := vk34M_pos k s q P Q Ψ
  haveI hMnz : NeZero M := ⟨hMpos.ne'⟩
  let S3 : ℕ := VKS3Count k s d P Q Ψ q p
  let sup : ℕ := (Finset.range p).sup (fun c => VKS4Count k s d P Q Ψ q p c)
  -- opaque predicates, so that `Fintype` instances stay under control
  obtain ⟨PrW, hPrW⟩ : ∃ Pr : (Fin d → ZMod p) → (Fin s → Fin ⌊Q⌋₊) → Prop,
      Pr = fun w x => vk34ρ p x ∈ VKFibre s d w :=
    ⟨fun w x => vk34ρ p x ∈ VKFibre s d w, rfl⟩
  obtain ⟨PrB, hPrB⟩ : ∃ Pr : ZMod p → (Fin s → Fin ⌊Q⌋₊) → Prop,
      Pr = fun b x => vk34ρ p x = (fun _ : Fin s => b) :=
    ⟨fun b x => vk34ρ p x = (fun _ : Fin s => b), rfl⟩
  -- generic bound on the equation vector
  have hw_gen : ∀ (Pr : (Fin s → Fin ⌊Q⌋₊) → Prop)
      (t : (vk34TZ k d P Ψ p × vk34TZ k d P Ψ p) ×
        ({x : Fin s → Fin ⌊Q⌋₊ // Pr x} × {x : Fin s → Fin ⌊Q⌋₊ // Pr x})),
      ∀ j : Fin k, (vk34Wq k s d P Q Ψ p Pr q t j).natAbs < M := by
    intro Pr t j
    exact vk34W_natAbs_lt k s q P Q Ψ t.1.1.1 t.1.2.1 t.2.1.1 t.2.2.1 j
  -- the bridge `S_3(p) = #{t : Quad True // W t = 0}`
  have hcardTotal : Fintype.card {t : (vk34TZ k d P Ψ p × vk34TZ k d P Ψ p) ×
        ({x : Fin s → Fin ⌊Q⌋₊ // (fun _ => True) x} ×
          {x : Fin s → Fin ⌊Q⌋₊ // (fun _ => True) x}) //
        ∀ j : Fin k, vk34Wq k s d P Q Ψ p (fun _ => True) q t j = 0} = S3 := by
    dsimp [S3]
    exact vk34_card_S3 k s d P Q Ψ q p hp
  -- the fibre decomposition
  have hdecomp : Fintype.card {t : (vk34TZ k d P Ψ p × vk34TZ k d P Ψ p) ×
        ({x : Fin s → Fin ⌊Q⌋₊ // (fun _ => True) x} ×
          {x : Fin s → Fin ⌊Q⌋₊ // (fun _ => True) x}) //
        ∀ j : Fin k, vk34Wq k s d P Q Ψ p (fun _ => True) q t j = 0} =
      ∑ w : Fin d → ZMod p,
        Fintype.card {t : (vk34TZ k d P Ψ p × vk34TZ k d P Ψ p) ×
          ({x : Fin s → Fin ⌊Q⌋₊ // PrW w x} ×
            {x : Fin s → Fin ⌊Q⌋₊ // PrW w x}) //
          ∀ j : Fin k, vk34Wq k s d P Q Ψ p (PrW w) q t j = 0} := by
    rw [vk34_card_fibre_decomp k s d P Q T Ψ q p hp hq hΨ hdk]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hPw : ∀ x : Fin s → Fin ⌊Q⌋₊,
        PrW w x = (vk34ρ p x ∈ VKFibre s d w) := by
      intro x
      have h := congrFun (congrFun hPrW w) x
      simpa using h
    refine Fintype.card_congr ?_
    exact
      { toFun := fun t =>
          ⟨⟨t.1.1, ⟨⟨t.1.2.1.1, Eq.mp (hPw _).symm t.1.2.1.2⟩,
              ⟨t.1.2.2.1, Eq.mp (hPw _).symm t.1.2.2.2⟩⟩⟩, by
            intro j
            have h := t.2 j
            simpa only [vk34Wq] using h⟩
        invFun := fun t =>
          ⟨⟨t.1.1, ⟨⟨t.1.2.1.1, Eq.mp (hPw _) t.1.2.1.2⟩,
              ⟨t.1.2.2.1, Eq.mp (hPw _) t.1.2.2.2⟩⟩⟩, by
            intro j
            have h := t.2 j
            simpa only [vk34Wq] using h⟩
        left_inv := fun t => Subtype.ext
          (Prod.ext rfl (Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)))
        right_inv := fun t => Subtype.ext
          (Prod.ext rfl (Prod.ext (Subtype.ext rfl) (Subtype.ext rfl))) }
  -- master identity per fibre
  have hmasterW : ∀ w : Fin d → ZMod p,
      (M : ℝ) ^ k * (Fintype.card {t : (vk34TZ k d P Ψ p × vk34TZ k d P Ψ p) ×
        ({x : Fin s → Fin ⌊Q⌋₊ // PrW w x} ×
          {x : Fin s → Fin ⌊Q⌋₊ // PrW w x}) //
        ∀ j : Fin k, vk34Wq k s d P Q Ψ p (PrW w) q t j = 0} : ℝ)
      = ∑ α : Fin k → ZMod M,
          ‖vk34F M k d P Ψ p α‖ ^ 2 * ‖vk34g M k s q Q (PrW w) α‖ ^ 2 := by
    intro w
    exact vk34_master_real M k s d q p P Q Ψ (PrW w) (fun t j => hw_gen _ t j)
  -- master identity per single residue class
  have hmasterB : ∀ b : ZMod p,
      (M : ℝ) ^ k * (Fintype.card {t : (vk34TZ k d P Ψ p × vk34TZ k d P Ψ p) ×
        ({x : Fin s → Fin ⌊Q⌋₊ // PrB b x} ×
          {x : Fin s → Fin ⌊Q⌋₊ // PrB b x}) //
        ∀ j : Fin k, vk34Wq k s d P Q Ψ p (PrB b) q t j = 0} : ℝ)
      = ∑ α : Fin k → ZMod M,
          ‖vk34F M k d P Ψ p α‖ ^ 2 * ‖vk34G M k q p Q b α‖ ^ (2 * s) := by
    intro b
    have h := vk34_master_real M k s d q p P Q Ψ (PrB b) (fun t j => hw_gen _ t j)
    rw [h]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hg : vk34g M k s q Q (PrB b) α = (vk34G M k q p Q b α) ^ s := by
      have hgs := vk34_g_single M k s q p Q b α
      simpa only [hPrB] using hgs
    rw [hg, norm_pow, ← pow_mul, show s * 2 = 2 * s by omega]
  -- cast of the fibre decomposition
  have hS3sum : (S3 : ℝ) = ∑ w : Fin d → ZMod p,
      (Fintype.card {t : (vk34TZ k d P Ψ p × vk34TZ k d P Ψ p) ×
        ({x : Fin s → Fin ⌊Q⌋₊ // PrW w x} ×
          {x : Fin s → Fin ⌊Q⌋₊ // PrW w x}) //
        ∀ j : Fin k, vk34Wq k s d P Q Ψ p (PrW w) q t j = 0} : ℝ) := by
    rw [← hcardTotal, hdecomp]
    push_cast
    rfl
  -- sum of the fibre master identities
  have hMasterSum : (M : ℝ) ^ k * (S3 : ℝ) =
      ∑ α : Fin k → ZMod M, ‖vk34F M k d P Ψ p α‖ ^ 2 *
        ∑ w : Fin d → ZMod p,
          ‖vk34g M k s q Q (PrW w) α‖ ^ 2 := by
    rw [hS3sum, Finset.mul_sum]
    calc ∑ w : Fin d → ZMod p,
          (M : ℝ) ^ k * (Fintype.card {t : (vk34TZ k d P Ψ p × vk34TZ k d P Ψ p) ×
            ({x : Fin s → Fin ⌊Q⌋₊ // PrW w x} ×
              {x : Fin s → Fin ⌊Q⌋₊ // PrW w x}) //
            ∀ j : Fin k, vk34Wq k s d P Q Ψ p (PrW w) q t j = 0} : ℝ)
        = ∑ w : Fin d → ZMod p, ∑ α : Fin k → ZMod M,
            ‖vk34F M k d P Ψ p α‖ ^ 2 * ‖vk34g M k s q Q (PrW w) α‖ ^ 2 := by
          refine Finset.sum_congr rfl fun w _ => hmasterW w
      _ = ∑ α : Fin k → ZMod M, ∑ w : Fin d → ZMod p,
            ‖vk34F M k d P Ψ p α‖ ^ 2 * ‖vk34g M k s q Q (PrW w) α‖ ^ 2 :=
          Finset.sum_comm
      _ = ∑ α : Fin k → ZMod M, ‖vk34F M k d P Ψ p α‖ ^ 2 *
            ∑ w : Fin d → ZMod p,
              ‖vk34g M k s q Q (PrW w) α‖ ^ 2 := by
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.mul_sum]
  -- the inequality
  have hbound : (M : ℝ) ^ k * (S3 : ℝ) ≤
      ((Nat.factorial d : ℝ) * (p : ℝ) ^ (2 * s - d - 1)) *
        ∑ b : ZMod p, (M : ℝ) ^ k *
          (Fintype.card {t : (vk34TZ k d P Ψ p × vk34TZ k d P Ψ p) ×
            ({x : Fin s → Fin ⌊Q⌋₊ // PrB b x} ×
              {x : Fin s → Fin ⌊Q⌋₊ // PrB b x}) //
            ∀ j : Fin k, vk34Wq k s d P Q Ψ p (PrB b) q t j = 0} : ℝ) := by
    rw [hMasterSum]
    calc ∑ α : Fin k → ZMod M, ‖vk34F M k d P Ψ p α‖ ^ 2 *
          ∑ w : Fin d → ZMod p, ‖vk34g M k s q Q (PrW w) α‖ ^ 2
        ≤ ∑ α : Fin k → ZMod M, ‖vk34F M k d P Ψ p α‖ ^ 2 *
            ((Nat.factorial d : ℝ) * (p : ℝ) ^ (2 * s - d - 1) *
              ∑ b : ZMod p, ‖vk34G M k q p Q b α‖ ^ (2 * s)) := by
          refine Finset.sum_le_sum fun α _ => ?_
          have hsg : ∑ w : Fin d → ZMod p, ‖vk34g M k s q Q (PrW w) α‖ ^ 2
              = ∑ w : Fin d → ZMod p,
                ‖vk34g M k s q Q (fun x => vk34ρ p x ∈ VKFibre s d w) α‖ ^ 2 := by
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [hPrW]
          rw [hsg]
          exact mul_le_mul_of_nonneg_left
            (vk34_sum_g_bound M k s q d p Q hp hdp hds α) (sq_nonneg _)
      _ = ((Nat.factorial d : ℝ) * (p : ℝ) ^ (2 * s - d - 1)) *
            ∑ b : ZMod p, ∑ α : Fin k → ZMod M,
              ‖vk34F M k d P Ψ p α‖ ^ 2 * ‖vk34G M k q p Q b α‖ ^ (2 * s) := by
          let C : ℝ := (Nat.factorial d : ℝ) * (p : ℝ) ^ (2 * s - d - 1)
          change (∑ α : Fin k → ZMod M, ‖vk34F M k d P Ψ p α‖ ^ 2 *
            (C * ∑ b : ZMod p, ‖vk34G M k q p Q b α‖ ^ (2 * s)))
            = C * ∑ b : ZMod p, ∑ α : Fin k → ZMod M,
              ‖vk34F M k d P Ψ p α‖ ^ 2 * ‖vk34G M k q p Q b α‖ ^ (2 * s)
          calc ∑ α : Fin k → ZMod M, ‖vk34F M k d P Ψ p α‖ ^ 2 *
                (C * ∑ b : ZMod p, ‖vk34G M k q p Q b α‖ ^ (2 * s))
              = ∑ α : Fin k → ZMod M, C * ∑ b : ZMod p,
                  ‖vk34F M k d P Ψ p α‖ ^ 2 * ‖vk34G M k q p Q b α‖ ^ (2 * s) := by
                refine Finset.sum_congr rfl fun α _ => ?_
                simp only [Finset.mul_sum]
                refine Finset.sum_congr rfl fun b _ => by ring
            _ = C * ∑ α : Fin k → ZMod M, ∑ b : ZMod p,
                  ‖vk34F M k d P Ψ p α‖ ^ 2 * ‖vk34G M k q p Q b α‖ ^ (2 * s) := by
                rw [Finset.mul_sum]
            _ = C * ∑ b : ZMod p, ∑ α : Fin k → ZMod M,
                  ‖vk34F M k d P Ψ p α‖ ^ 2 * ‖vk34G M k q p Q b α‖ ^ (2 * s) := by
                congr 1
                exact Finset.sum_comm
      _ = ((Nat.factorial d : ℝ) * (p : ℝ) ^ (2 * s - d - 1)) *
            ∑ b : ZMod p, (M : ℝ) ^ k *
              (Fintype.card {t : (vk34TZ k d P Ψ p × vk34TZ k d P Ψ p) ×
                ({x : Fin s → Fin ⌊Q⌋₊ // PrB b x} ×
                  {x : Fin s → Fin ⌊Q⌋₊ // PrB b x}) //
                ∀ j : Fin k, vk34Wq k s d P Q Ψ p (PrB b) q t j = 0} : ℝ) := by
          congr 1
          refine Finset.sum_congr rfl fun b _ => ?_
          exact (hmasterB b).symm
  -- cancel `M ^ k`
  have hMkpos : (0 : ℝ) < (M : ℝ) ^ k := pow_pos (by exact_mod_cast hMpos) k
  have hbound' : (M : ℝ) ^ k * (S3 : ℝ) ≤ (M : ℝ) ^ k *
      (((Nat.factorial d : ℝ) * (p : ℝ) ^ (2 * s - d - 1)) *
        ∑ b : ZMod p,
          (Fintype.card {t : (vk34TZ k d P Ψ p × vk34TZ k d P Ψ p) ×
            ({x : Fin s → Fin ⌊Q⌋₊ // PrB b x} ×
              {x : Fin s → Fin ⌊Q⌋₊ // PrB b x}) //
            ∀ j : Fin k, vk34Wq k s d P Q Ψ p (PrB b) q t j = 0} : ℝ)) := by
    calc (M : ℝ) ^ k * (S3 : ℝ)
        ≤ ((Nat.factorial d : ℝ) * (p : ℝ) ^ (2 * s - d - 1)) *
            ∑ b : ZMod p, (M : ℝ) ^ k *
              (Fintype.card {t : (vk34TZ k d P Ψ p × vk34TZ k d P Ψ p) ×
                ({x : Fin s → Fin ⌊Q⌋₊ // PrB b x} ×
                  {x : Fin s → Fin ⌊Q⌋₊ // PrB b x}) //
                ∀ j : Fin k, vk34Wq k s d P Q Ψ p (PrB b) q t j = 0} : ℝ) := hbound
      _ = (M : ℝ) ^ k *
            (((Nat.factorial d : ℝ) * (p : ℝ) ^ (2 * s - d - 1)) *
              ∑ b : ZMod p,
                (Fintype.card {t : (vk34TZ k d P Ψ p × vk34TZ k d P Ψ p) ×
                  ({x : Fin s → Fin ⌊Q⌋₊ // PrB b x} ×
                    {x : Fin s → Fin ⌊Q⌋₊ // PrB b x}) //
                  ∀ j : Fin k, vk34Wq k s d P Q Ψ p (PrB b) q t j = 0} : ℝ)) := by
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          ring
  have hS3_le : (S3 : ℝ) ≤
      ((Nat.factorial d : ℝ) * (p : ℝ) ^ (2 * s - d - 1)) *
        ∑ b : ZMod p,
          (Fintype.card {t : (vk34TZ k d P Ψ p × vk34TZ k d P Ψ p) ×
            ({x : Fin s → Fin ⌊Q⌋₊ // PrB b x} ×
              {x : Fin s → Fin ⌊Q⌋₊ // PrB b x}) //
            ∀ j : Fin k, vk34Wq k s d P Q Ψ p (PrB b) q t j = 0} : ℝ) :=
    (mul_le_mul_iff_of_pos_left hMkpos).mp hbound'
  -- reindex `b : ZMod p` by `c : Fin p`, `b = -c`
  let σ : Fin p ≃ ZMod p :=
    { toFun := fun c => -((c.val : ℕ) : ZMod p)
      invFun := fun b => ⟨(-b).val, ZMod.val_lt (-b)⟩
      left_inv := by
        intro c
        apply Fin.ext
        simp only [neg_neg, ZMod.val_natCast]
        exact Nat.mod_eq_of_lt c.isLt
      right_inv := by
        intro b
        simp only
        rw [ZMod.natCast_zmod_val, neg_neg] }
  have hcardB_eq : ∀ c : Fin p,
      Fintype.card {t : (vk34TZ k d P Ψ p × vk34TZ k d P Ψ p) ×
        ({x : Fin s → Fin ⌊Q⌋₊ // PrB (σ c) x} ×
          {x : Fin s → Fin ⌊Q⌋₊ // PrB (σ c) x}) //
        ∀ j : Fin k, vk34Wq k s d P Q Ψ p (PrB (σ c)) q t j = 0}
      = VKS4Count k s d P Q Ψ q p c.val := by
    intro c
    have h := vk34_card_single k s d P Q T Ψ q p c.val hp hQ c.isLt
    have hσ : σ c = -((c.val : ℕ) : ZMod p) := rfl
    rw [hσ, ← h]
    have hPb : ∀ x : Fin s → Fin ⌊Q⌋₊,
        PrB (-((c.val : ℕ) : ZMod p)) x =
          (vk34ρ p x = (fun _ : Fin s => -((c.val : ℕ) : ZMod p))) := by
      intro x
      have hh := congrFun (congrFun hPrB (-((c.val : ℕ) : ZMod p))) x
      simpa using hh
    refine Fintype.card_congr ?_
    exact
      { toFun := fun t =>
          ⟨⟨t.1.1, ⟨⟨t.1.2.1.1, Eq.mp (hPb _) t.1.2.1.2⟩,
              ⟨t.1.2.2.1, Eq.mp (hPb _) t.1.2.2.2⟩⟩⟩, by
            intro j
            have hh := t.2 j
            simpa only [vk34Wq] using hh⟩
        invFun := fun t =>
          ⟨⟨t.1.1, ⟨⟨t.1.2.1.1, Eq.mp (hPb _).symm t.1.2.1.2⟩,
              ⟨t.1.2.2.1, Eq.mp (hPb _).symm t.1.2.2.2⟩⟩⟩, by
            intro j
            have hh := t.2 j
            simpa only [vk34Wq] using hh⟩
        left_inv := fun t => Subtype.ext
          (Prod.ext rfl (Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)))
        right_inv := fun t => Subtype.ext
          (Prod.ext rfl (Prod.ext (Subtype.ext rfl) (Subtype.ext rfl))) }
  have hsum_b : ∑ b : ZMod p,
      (Fintype.card {t : (vk34TZ k d P Ψ p × vk34TZ k d P Ψ p) ×
        ({x : Fin s → Fin ⌊Q⌋₊ // PrB b x} ×
          {x : Fin s → Fin ⌊Q⌋₊ // PrB b x}) //
        ∀ j : Fin k, vk34Wq k s d P Q Ψ p (PrB b) q t j = 0} : ℝ)
      = ∑ c ∈ Finset.range p, (VKS4Count k s d P Q Ψ q p c : ℝ) := by
    calc ∑ b : ZMod p,
          (Fintype.card {t : (vk34TZ k d P Ψ p × vk34TZ k d P Ψ p) ×
            ({x : Fin s → Fin ⌊Q⌋₊ // PrB b x} ×
              {x : Fin s → Fin ⌊Q⌋₊ // PrB b x}) //
            ∀ j : Fin k, vk34Wq k s d P Q Ψ p (PrB b) q t j = 0} : ℝ)
        = ∑ c : Fin p,
            (Fintype.card {t : (vk34TZ k d P Ψ p × vk34TZ k d P Ψ p) ×
              ({x : Fin s → Fin ⌊Q⌋₊ // PrB (σ c) x} ×
                {x : Fin s → Fin ⌊Q⌋₊ // PrB (σ c) x}) //
              ∀ j : Fin k, vk34Wq k s d P Q Ψ p (PrB (σ c)) q t j = 0} : ℝ) :=
          (Fintype.sum_equiv σ _ _ (fun c => rfl)).symm
      _ = ∑ c : Fin p, (VKS4Count k s d P Q Ψ q p c.val : ℝ) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [hcardB_eq c]
      _ = ∑ c ∈ Finset.range p, (VKS4Count k s d P Q Ψ q p c : ℝ) := by
          rw [Fin.sum_univ_eq_sum_range (fun c => (VKS4Count k s d P Q Ψ q p c : ℝ)) p]
  -- bound the sum by `p * sup`
  have hsum_le : ∑ c ∈ Finset.range p, (VKS4Count k s d P Q Ψ q p c : ℝ) ≤
      (p : ℝ) * (sup : ℝ) := by
    have hle : ∀ c ∈ Finset.range p, VKS4Count k s d P Q Ψ q p c ≤ sup := by
      intro c hc
      exact Finset.le_sup hc
    calc ∑ c ∈ Finset.range p, (VKS4Count k s d P Q Ψ q p c : ℝ)
        ≤ ∑ c ∈ Finset.range p, (sup : ℝ) := by
          refine Finset.sum_le_sum fun c hc => ?_
          exact_mod_cast hle c hc
      _ = (Finset.range p).card * (sup : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = (p : ℝ) * (sup : ℝ) := by simp
  -- final chain
  have hfinal : (S3 : ℝ) ≤
      ((Nat.factorial d * p ^ (2 * s - d) * sup : ℕ) : ℝ) := by
    have hCnonneg : (0 : ℝ) ≤ (Nat.factorial d : ℝ) * (p : ℝ) ^ (2 * s - d - 1) := by
      positivity
    have hpow2 : (p : ℝ) ^ (2 * s - d - 1) * (p : ℝ) = (p : ℝ) ^ (2 * s - d) := by
      rw [← pow_succ]
      congr 1
      omega
    calc (S3 : ℝ)
        ≤ ((Nat.factorial d : ℝ) * (p : ℝ) ^ (2 * s - d - 1)) *
            ∑ b : ZMod p,
              (Fintype.card {t : (vk34TZ k d P Ψ p × vk34TZ k d P Ψ p) ×
                ({x : Fin s → Fin ⌊Q⌋₊ // PrB b x} ×
                  {x : Fin s → Fin ⌊Q⌋₊ // PrB b x}) //
                ∀ j : Fin k, vk34Wq k s d P Q Ψ p (PrB b) q t j = 0} : ℝ) := hS3_le
      _ = ((Nat.factorial d : ℝ) * (p : ℝ) ^ (2 * s - d - 1)) *
            ∑ c ∈ Finset.range p, (VKS4Count k s d P Q Ψ q p c : ℝ) := by rw [hsum_b]
      _ ≤ ((Nat.factorial d : ℝ) * (p : ℝ) ^ (2 * s - d - 1)) * ((p : ℝ) * (sup : ℝ)) := by
          exact mul_le_mul_of_nonneg_left hsum_le hCnonneg
      _ = ((Nat.factorial d * p ^ (2 * s - d) * sup : ℕ) : ℝ) := by
          push_cast
          dsimp [sup]
          rw [mul_assoc ((Nat.factorial d : ℝ)) ((p : ℝ) ^ (2 * s - d - 1)) ((p : ℝ) * _)]
          rw [← mul_assoc ((p : ℝ) ^ (2 * s - d - 1)) (p : ℝ) _]
          rw [hpow2]
          ring
  exact_mod_cast hfinal

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
