import Mathlib
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.VKIntegralAux.Lemma32Aux.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.VKIntegralAux.Lemma32Aux.DiscreteFourier
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.VKIntegralAux.Lemma32Aux.NewtonFibre

/-!
# Partial reference implementation for `S3ToS4.lean` (corrected statement with `d <= k`)

**Status: PARTIAL — this file compiles, contains no `sorry`/`axiom`/`native_decide`, but proves
only the first half of the assembly.**  It is a *document*: it lives in `docs/shared/`, is not
imported by mainline, and is intended as a head start for card `FIX_M02D6C2A1CAE_S34C`.

What is proved here (all for the corrected hypothesis set `d <= k`, `1 <= q`):

* the discrete character toolkit (copied verbatim from `Lemma32Aux/S4VsS6.lean`: `vkChar`,
  `vkVecChar`, `sum_vkVecChar_eq`, `vkVecChar_sum_finset`, `natAbs_sum_le`);
* the vectors `vk34V` (`(sum_i Psi_j(z_i))_j`), `vk34U` (`(q^{j+1}(u+1)^{j+1})_j`),
  `vk34W` (`V z - V w + sum_i U(x_i) - sum_i U(y_i)`), the nonsingular `z`-type `vk34TZ`
  and the residue vector `vk34ρ` (note: coordinates are `x_i + 1`, as in `VKCountKCond`);
* `vk34_same_fibre` — **fibre rigidity**: if `d <= k`, `1 <= q` and `Psi` has type `(d,T)`
  then `W = 0` forces `sum_i x_i^{j+1} = sum_i y_i^{j+1}` in `ZMod p` for all `j < d`;
* `vk34_F_mul_star`, `vk34_g_mul_star` and the **master identity** `vk34_master`:
  for any predicate `Pr` on `x`-tuples,
  `sum_alpha |F alpha|^2 |g alpha|^2 = M^k * #{t : (TZ x TZ) x (X x X) // W t = 0}`
  (the `S4VsS6.vkS46_master` argument with `Fin s -> Fin N` replaced by `{x // Pr x}`);
* the **residue-class factorisation**: `vk34_sum_fibre_map` (a fixed residue vector `c`
  gives `prod_i G_{c_i}`) and `vk34_g_Xc` (summing over `C : Finset (Fin s -> ZMod p)`).

What remains (blueprint in `S3ToS4-proofplan-addendum.md`):

1. the bridge `VKS3Count = #{t : Quad (fun _ => True) // W t = 0}` (the `p.Prime` splitting
   `p | J(z) J(w) <-> p | J(z) or p | J(w)` plus `vk34_cond_iff`);
2. the combinatorial fibre split `S_3 = sum_w #{... x,y in VKFibre s d w, W = 0}`;
3. Cauchy–Schwarz + AM–GM pointwise in `alpha` (using `vk_amgm_complex`);
4. the bijection `Fin floor((Q+c)/p) <-> {x : Fin floor(Q) // ((x+1 : ZMod p) = -(c : ZMod p))}`
   identifying the fibre `{const b}` count with `VKS4Count k s d P Q Psi q p c`;
5. the final bookkeeping (`vkFibre_card`, `sum_c f (c i) = p^(s-1) sum_b f (const b)`).

## Practical warnings (from the failed attempt)

* `Fintype (ZMod p)` requires `[NeZero p]` (for `p = 0`, `ZMod 0 = Z` is infinite); obtain it
  from `hp : p.Prime` via `haveI : NeZero p := ⟨hp.ne_zero⟩`.
* Do **not** try `Fintype.card_congr` between `VKS3Count`'s subtype and a subtype of a
  different ambient type (`... x {x // Pr x}`): the `Fintype` instances synthesized for
  `{x // (fun _ => True) x}` are not definitionally equal across elaborations
  (`instDecidableTrue` vs `Classical.propDecidable`), and instance unification spins
  (`whnf` timeout at 3M heartbeats).  Use `Fintype.card_subtype` +
  `Finset.card_bij` between the two filtered `Finset`s instead.
* `d <= k` is essential (the pinned statement of `FIX_M02D6C2A1CAE_S34B` without it is false;
  see `S3ToS4-counterexample2.lean`).
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

noncomputable section

open scoped BigOperators
open Classical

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

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
