import Mathlib
import ErdosDiscrepancy.Impl.VKNonSingularAux.Taylor

/-!
# Formal implicit function theorem over `PowerSeries`

This file provides `VKFormalLiftStatement`, `VKFormalLiftUniqueStatement`,
`VKFormalIFTStatement`, and its proof `vk_formal_ift`.

Statement source: `docs/shared/notes/M02D6C2A1CBC_WOOLEY-plan.md`, item 3
(`VKFormalIFTStatement`), used in the Matoušek–Chen–Kayal–Wigderson route to
Ford's Lemma 2.4 (Wooley's lemma).

Given a field `K`, polynomials `f : Fin d → MvPolynomial (Fin d) K`, a base point
`a : Fin d → K` at which the Jacobian matrix `J i j = (∂_i f_j)(a)` has unit
determinant, and right-hand sides `δ : Fin d → PowerSeries K` with
`constantCoeff K (δ j) = eval a (f j)`:
1. (`VKFormalLiftStatement`) There exists `x : Fin d → PowerSeries K` with
   `constantCoeff K (x i) = a i` and `eval₂ (PowerSeries.C K) x (f j) = δ j`.
2. (`VKFormalLiftUniqueStatement`) Any two solutions `x, x'` with constant term
   `a` whose right-hand sides `δ, δ'` agree in degrees `< M` also agree in
   degrees `< M`.
-/

noncomputable section

open scoped BigOperators Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-- Existence half of the formal implicit function theorem over `PowerSeries K`. -/
def VKFormalLiftStatement : Prop :=
  ∀ (K : Type) [Field K] (d : ℕ)
    (f : Fin d → MvPolynomial (Fin d) K) (a : Fin d → K)
    (hjac : IsUnit (Matrix.det (Matrix.of fun i j : Fin d =>
        MvPolynomial.eval a (MvPolynomial.pderiv i (f j)))))
    (δ : Fin d → PowerSeries K),
    (∀ j, PowerSeries.constantCoeff K (δ j) = MvPolynomial.eval a (f j)) →
    ∃ x : Fin d → PowerSeries K,
      (∀ i, PowerSeries.constantCoeff K (x i) = a i) ∧
      (∀ j, MvPolynomial.eval₂ (PowerSeries.C K) x (f j) = δ j)

/-- Uniqueness modulo `X ^ M` half of the formal implicit function theorem over
`PowerSeries K`. -/
def VKFormalLiftUniqueStatement : Prop :=
  ∀ (K : Type) [Field K] (d : ℕ)
    (f : Fin d → MvPolynomial (Fin d) K) (a : Fin d → K)
    (hjac : IsUnit (Matrix.det (Matrix.of fun i j : Fin d =>
        MvPolynomial.eval a (MvPolynomial.pderiv i (f j)))))
    (M : ℕ) (δ δ' : Fin d → PowerSeries K)
    (hδ : ∀ j n, n < M → PowerSeries.coeff K n (δ j) = PowerSeries.coeff K n (δ' j))
    (x x' : Fin d → PowerSeries K)
    (hx : ∀ i, PowerSeries.constantCoeff K (x i) = a i)
    (hx' : ∀ i, PowerSeries.constantCoeff K (x' i) = a i)
    (hfx : ∀ j, MvPolynomial.eval₂ (PowerSeries.C K) x (f j) = δ j)
    (hfx' : ∀ j, MvPolynomial.eval₂ (PowerSeries.C K) x' (f j) = δ' j),
    ∀ i n, n < M → PowerSeries.coeff K n (x i) = PowerSeries.coeff K n (x' i)

/-- Combined formal implicit function theorem over `PowerSeries K`. -/
def VKFormalIFTStatement : Prop :=
  VKFormalLiftStatement ∧ VKFormalLiftUniqueStatement

namespace VKFormalIFTAux

private lemma coeff_X_pow_mul_eq_zero {K : Type} [CommRing K] {m n : ℕ}
    (h : n < m) (ψ : PowerSeries K) :
    PowerSeries.coeff K n ((PowerSeries.X : PowerSeries K) ^ m * ψ) = 0 := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have h1 : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
  have hne : p.1 ≠ m := by omega
  rw [PowerSeries.coeff_X_pow, if_neg hne, zero_mul]

private lemma coeff_X_pow_mul_add {K : Type} [CommRing K] (m k : ℕ) (ψ : PowerSeries K) :
    PowerSeries.coeff K (m + k) ((PowerSeries.X : PowerSeries K) ^ m * ψ) =
      PowerSeries.coeff K k ψ := by
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single (m, k)]
  · rw [PowerSeries.coeff_X_pow, if_pos rfl, one_mul]
  · intro p hp hne
    have hsum : p.1 + p.2 = m + k := Finset.mem_antidiagonal.mp hp
    have hp1 : p.1 ≠ m := by
      intro hm
      apply hne
      ext
      · exact hm
      · omega
    rw [PowerSeries.coeff_X_pow, if_neg hp1, zero_mul]
  · intro hmem
    exact False.elim (hmem (Finset.mem_antidiagonal.mpr rfl))

private lemma coeff_X_pow_mul_self {K : Type} [CommRing K] (m : ℕ) (ψ : PowerSeries K) :
    PowerSeries.coeff K m ((PowerSeries.X : PowerSeries K) ^ m * ψ) =
      PowerSeries.constantCoeff K ψ := by
  have h := coeff_X_pow_mul_add m 0 ψ
  rw [add_zero, PowerSeries.coeff_zero_eq_constantCoeff] at h
  exact h

private lemma eq_add_X_pow_mul_of_coeff_eq {K : Type} [CommRing K] {m : ℕ}
    {p q : PowerSeries K}
    (h : ∀ k < m, PowerSeries.coeff K k p = PowerSeries.coeff K k q) :
    ∃ r : PowerSeries K,
      p = q + (PowerSeries.X : PowerSeries K) ^ m * r ∧
      PowerSeries.constantCoeff K r = PowerSeries.coeff K m p - PowerSeries.coeff K m q := by
  refine ⟨PowerSeries.mk fun k => PowerSeries.coeff K (m + k) (p - q), ?_, ?_⟩
  · ext n
    rw [map_add]
    by_cases hn : n < m
    · rw [coeff_X_pow_mul_eq_zero hn, add_zero]
      exact h n hn
    · push_neg at hn
      have hdecomp : n = m + (n - m) := by omega
      conv_rhs => rw [hdecomp, coeff_X_pow_mul_add, PowerSeries.coeff_mk]
      rw [← hdecomp, map_sub]
      ring
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk, add_zero, map_sub]

private lemma constantCoeff_eval₂ {K : Type} [CommRing K] {d : ℕ}
    (x : Fin d → PowerSeries K) (g : MvPolynomial (Fin d) K) :
    PowerSeries.constantCoeff K (MvPolynomial.eval₂ (PowerSeries.C K) x g) =
      MvPolynomial.eval (fun i => PowerSeries.constantCoeff K (x i)) g := by
  induction g using MvPolynomial.induction_on with
  | h_C c =>
      simp [MvPolynomial.eval₂_C, MvPolynomial.eval_C]
  | h_add p q hp hq =>
      rw [MvPolynomial.eval₂_add, map_add, hp, hq, MvPolynomial.eval_add]
  | h_X p i hp =>
      rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul, hp,
        MvPolynomial.eval_mul, MvPolynomial.eval_X]

private lemma eval_pderiv_map_C {K : Type} [CommRing K] {d : ℕ}
    (y : Fin d → PowerSeries K) (i : Fin d) (g : MvPolynomial (Fin d) K) :
    MvPolynomial.eval y (MvPolynomial.pderiv i (MvPolynomial.map (PowerSeries.C K) g)) =
      MvPolynomial.eval₂ (PowerSeries.C K) y (MvPolynomial.pderiv i g) := by
  rw [MvPolynomial.pderiv_map, MvPolynomial.eval_map]

private lemma coeff_eval₂_eq_of_agree_lt {K : Type} [CommRing K] {d : ℕ}
    (g : MvPolynomial (Fin d) K) {x y : Fin d → PowerSeries K} {n : ℕ}
    (hxy : ∀ i, ∀ k < n, PowerSeries.coeff K k (x i) = PowerSeries.coeff K k (y i)) :
    ∀ k < n,
      PowerSeries.coeff K k (MvPolynomial.eval₂ (PowerSeries.C K) x g) =
        PowerSeries.coeff K k (MvPolynomial.eval₂ (PowerSeries.C K) y g) := by
  intro k hk
  have hex : ∀ i : Fin d, ∃ r : PowerSeries K,
      x i = y i + (PowerSeries.X : PowerSeries K) ^ n * r ∧
      PowerSeries.constantCoeff K r = PowerSeries.coeff K n (x i) - PowerSeries.coeff K n (y i) :=
    fun i => eq_add_X_pow_mul_of_coeff_eq (hxy i)
  choose h hh_eq _ using hex
  obtain ⟨r, hr⟩ := vk_taylor (PowerSeries K) d (MvPolynomial.map (PowerSeries.C K) g) y h
    ((PowerSeries.X : PowerSeries K) ^ n)
  have hfun : (fun i => y i + (PowerSeries.X : PowerSeries K) ^ n * h i) = x :=
    funext fun i => (hh_eq i).symm
  rw [hfun, MvPolynomial.eval_map, MvPolynomial.eval_map] at hr
  rw [hr, map_add, map_add]
  have h1 : PowerSeries.coeff K k
      ((PowerSeries.X : PowerSeries K) ^ n *
        ∑ i : Fin d, h i * MvPolynomial.eval y
          (MvPolynomial.pderiv i (MvPolynomial.map (PowerSeries.C K) g))) = 0 :=
    coeff_X_pow_mul_eq_zero hk _
  have h2 : PowerSeries.coeff K k (((PowerSeries.X : PowerSeries K) ^ n) ^ 2 * r) = 0 := by
    rw [← pow_mul]
    exact coeff_X_pow_mul_eq_zero (by omega) r
  rw [h1, h2, add_zero, add_zero]

private lemma coeff_eval₂_at_of_agree_lt {K : Type} [CommRing K] {d : ℕ}
    (g : MvPolynomial (Fin d) K) {a : Fin d → K} {x y : Fin d → PowerSeries K} {n : ℕ}
    (hn : 1 ≤ n)
    (hy : ∀ i, PowerSeries.constantCoeff K (y i) = a i)
    (hxy : ∀ i, ∀ k < n, PowerSeries.coeff K k (x i) = PowerSeries.coeff K k (y i)) :
    PowerSeries.coeff K n (MvPolynomial.eval₂ (PowerSeries.C K) x g) =
      PowerSeries.coeff K n (MvPolynomial.eval₂ (PowerSeries.C K) y g) +
        ∑ i : Fin d, (PowerSeries.coeff K n (x i) - PowerSeries.coeff K n (y i)) *
          MvPolynomial.eval a (MvPolynomial.pderiv i g) := by
  have hex : ∀ i : Fin d, ∃ r : PowerSeries K,
      x i = y i + (PowerSeries.X : PowerSeries K) ^ n * r ∧
      PowerSeries.constantCoeff K r = PowerSeries.coeff K n (x i) - PowerSeries.coeff K n (y i) :=
    fun i => eq_add_X_pow_mul_of_coeff_eq (hxy i)
  choose h hh_eq hh_c using hex
  obtain ⟨r, hr⟩ := vk_taylor (PowerSeries K) d (MvPolynomial.map (PowerSeries.C K) g) y h
    ((PowerSeries.X : PowerSeries K) ^ n)
  have hfun : (fun i => y i + (PowerSeries.X : PowerSeries K) ^ n * h i) = x :=
    funext fun i => (hh_eq i).symm
  rw [hfun, MvPolynomial.eval_map, MvPolynomial.eval_map] at hr
  rw [hr, map_add, map_add]
  have h2 : PowerSeries.coeff K n (((PowerSeries.X : PowerSeries K) ^ n) ^ 2 * r) = 0 := by
    rw [← pow_mul]
    exact coeff_X_pow_mul_eq_zero (by omega) r
  rw [h2, add_zero, coeff_X_pow_mul_self, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, hh_c i, eval_pderiv_map_C, constantCoeff_eval₂]
  have hya : (fun k => PowerSeries.constantCoeff K (y k)) = a := funext hy
  rw [hya]

private def approxSeq {K : Type} [Field K] {d : ℕ}
    (f : Fin d → MvPolynomial (Fin d) K) (a : Fin d → K)
    (δ : Fin d → PowerSeries K) : ℕ → (Fin d → PowerSeries K)
  | 0 => fun i => PowerSeries.C K (a i)
  | n + 1 =>
      let y := approxSeq f a δ n
      let J : Matrix (Fin d) (Fin d) K :=
        Matrix.of fun i j : Fin d => MvPolynomial.eval a (MvPolynomial.pderiv i (f j))
      let res : Fin d → K := fun j =>
        PowerSeries.coeff K (n + 1) (δ j) -
          PowerSeries.coeff K (n + 1) (MvPolynomial.eval₂ (PowerSeries.C K) y (f j))
      let step : Fin d → K := Matrix.vecMul res J⁻¹
      fun i => y i + (PowerSeries.X : PowerSeries K) ^ (n + 1) * PowerSeries.C K (step i)

private lemma approxSeq_coeff_lt {K : Type} [Field K] {d : ℕ}
    (f : Fin d → MvPolynomial (Fin d) K) (a : Fin d → K) (δ : Fin d → PowerSeries K)
    (n : ℕ) (i : Fin d) {k : ℕ} (hk : k < n + 1) :
    PowerSeries.coeff K k (approxSeq f a δ (n + 1) i) =
      PowerSeries.coeff K k (approxSeq f a δ n i) := by
  simp only [approxSeq, map_add]
  rw [coeff_X_pow_mul_eq_zero hk, add_zero]

private lemma approxSeq_coeff_mono {K : Type} [Field K] {d : ℕ}
    (f : Fin d → MvPolynomial (Fin d) K) (a : Fin d → K) (δ : Fin d → PowerSeries K)
    {n m : ℕ} (hnm : n ≤ m) (i : Fin d) {k : ℕ} (hk : k ≤ n) :
    PowerSeries.coeff K k (approxSeq f a δ m i) =
      PowerSeries.coeff K k (approxSeq f a δ n i) := by
  induction m with
  | zero =>
      have hn0 : n = 0 := by omega
      subst hn0
      rfl
  | succ m ih =>
      by_cases hle : n ≤ m
      · rw [approxSeq_coeff_lt f a δ m i (by omega), ih hle]
      · have hnm' : m + 1 = n := by omega
        rw [hnm']

private lemma approxSeq_constantCoeff {K : Type} [Field K] {d : ℕ}
    (f : Fin d → MvPolynomial (Fin d) K) (a : Fin d → K) (δ : Fin d → PowerSeries K)
    (n : ℕ) (i : Fin d) :
    PowerSeries.constantCoeff K (approxSeq f a δ n i) = a i := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff,
    approxSeq_coeff_mono f a δ (Nat.zero_le n) i (le_refl 0)]
  simp [approxSeq]

private lemma approxSeq_eval_coeff {K : Type} [Field K] {d : ℕ}
    (f : Fin d → MvPolynomial (Fin d) K) (a : Fin d → K)
    (hjac : IsUnit (Matrix.det (Matrix.of fun i j : Fin d =>
        MvPolynomial.eval a (MvPolynomial.pderiv i (f j)))))
    (δ : Fin d → PowerSeries K)
    (hδ0 : ∀ j, PowerSeries.constantCoeff K (δ j) = MvPolynomial.eval a (f j))
    (n : ℕ) (j : Fin d) :
    PowerSeries.coeff K n (MvPolynomial.eval₂ (PowerSeries.C K) (approxSeq f a δ n) (f j)) =
      PowerSeries.coeff K n (δ j) := by
  cases n with
  | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_eval₂, hδ0 j]
      congr 1
  | succ n =>
      let y := approxSeq f a δ n
      let J : Matrix (Fin d) (Fin d) K :=
        Matrix.of fun i j : Fin d => MvPolynomial.eval a (MvPolynomial.pderiv i (f j))
      let res : Fin d → K := fun j =>
        PowerSeries.coeff K (n + 1) (δ j) -
          PowerSeries.coeff K (n + 1) (MvPolynomial.eval₂ (PowerSeries.C K) y (f j))
      let step : Fin d → K := Matrix.vecMul res J⁻¹
      have hxy : ∀ i, ∀ k < n + 1,
          PowerSeries.coeff K k (approxSeq f a δ (n + 1) i) = PowerSeries.coeff K k (y i) :=
        fun i k hk => approxSeq_coeff_lt f a δ n i hk
      have hcat := coeff_eval₂_at_of_agree_lt (f j) (a := a) (Nat.succ_pos n)
        (fun i => approxSeq_constantCoeff f a δ n i) hxy
      rw [hcat]
      have hdiff : ∀ i : Fin d,
          PowerSeries.coeff K (n + 1) (approxSeq f a δ (n + 1) i) -
            PowerSeries.coeff K (n + 1) (y i) = step i := by
        intro i
        change PowerSeries.coeff K (n + 1)
            (y i + (PowerSeries.X : PowerSeries K) ^ (n + 1) * PowerSeries.C K (step i)) -
            PowerSeries.coeff K (n + 1) (y i) = step i
        rw [map_add, coeff_X_pow_mul_self, PowerSeries.constantCoeff_C]
        ring
      have hsum : ∑ i : Fin d,
            (PowerSeries.coeff K (n + 1) (approxSeq f a δ (n + 1) i) -
              PowerSeries.coeff K (n + 1) (y i)) *
            MvPolynomial.eval a (MvPolynomial.pderiv i (f j)) = res j := by
        have h1 : ∑ i : Fin d,
              (PowerSeries.coeff K (n + 1) (approxSeq f a δ (n + 1) i) -
                PowerSeries.coeff K (n + 1) (y i)) *
              MvPolynomial.eval a (MvPolynomial.pderiv i (f j)) =
            Matrix.vecMul step J j := by
          simp only [Matrix.vecMul, dotProduct, J, Matrix.of_apply]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hdiff i]
        rw [h1]
        have hvm : Matrix.vecMul step J = res := by
          dsimp only [step]
          rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul J hjac, Matrix.vecMul_one]
        exact congrFun hvm j
      rw [hsum]
      dsimp only [res]
      ring

private theorem vk_formal_lift : VKFormalLiftStatement := by
  intro K _ d f a hjac δ hδ0
  let x : Fin d → PowerSeries K :=
    fun i => PowerSeries.mk fun k => PowerSeries.coeff K k (approxSeq f a δ k i)
  refine ⟨x, ?_, ?_⟩
  · intro i
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk]
    simp [approxSeq]
  · intro j
    ext n
    have hagree : ∀ i, ∀ k < n + 1,
        PowerSeries.coeff K k (x i) = PowerSeries.coeff K k (approxSeq f a δ n i) := by
      intro i k hk
      dsimp only [x]
      rw [PowerSeries.coeff_mk]
      exact (approxSeq_coeff_mono f a δ (by omega : k ≤ n) i (le_refl k)).symm
    rw [coeff_eval₂_eq_of_agree_lt (f j) hagree n (Nat.lt_succ_self n)]
    exact approxSeq_eval_coeff f a hjac δ hδ0 n j

private theorem vk_formal_lift_unique : VKFormalLiftUniqueStatement := by
  intro K _ d f a hjac M
  induction M with
  | zero =>
      intro δ δ' _ x x' _ _ _ _ i n hn
      omega
  | succ M ih =>
      intro δ δ' hδ x x' hx hx' hfx hfx' i n hn
      have hlt : ∀ i' k, k < M → PowerSeries.coeff K k (x i') = PowerSeries.coeff K k (x' i') :=
        ih δ δ' (fun j k hk => hδ j k (Nat.lt_succ_of_lt hk)) x x' hx hx' hfx hfx'
      by_cases hkn : n < M
      · exact hlt i n hkn
      · have hne : n = M := by omega
        subst hne
        cases n with
        | zero =>
            rw [PowerSeries.coeff_zero_eq_constantCoeff, hx i, hx' i]
        | succ m =>
            let J : Matrix (Fin d) (Fin d) K :=
              Matrix.of fun i' j' : Fin d => MvPolynomial.eval a (MvPolynomial.pderiv i' (f j'))
            let c : Fin d → K := fun i' =>
              PowerSeries.coeff K (m + 1) (x i') - PowerSeries.coeff K (m + 1) (x' i')
            have hvec : Matrix.vecMul c J = 0 := by
              ext j
              simp only [Matrix.vecMul, dotProduct, J, Matrix.of_apply, Pi.zero_apply, c]
              have hcat := coeff_eval₂_at_of_agree_lt (f j) (a := a) (Nat.succ_pos m) hx' hlt
              rw [hfx j, hfx' j, hδ j (m + 1) (Nat.lt_succ_self (m + 1))] at hcat
              exact add_left_cancel (hcat.symm.trans (add_zero _).symm)
            have hc0 : c = 0 := by
              calc c = Matrix.vecMul c 1 := (Matrix.vecMul_one c).symm
                _ = Matrix.vecMul c (J * J⁻¹) := by rw [Matrix.mul_nonsing_inv J hjac]
                _ = Matrix.vecMul (Matrix.vecMul c J) J⁻¹ := (Matrix.vecMul_vecMul c J J⁻¹).symm
                _ = Matrix.vecMul 0 J⁻¹ := by rw [hvec]
                _ = 0 := Matrix.zero_vecMul J⁻¹
            have hci : c i = 0 := congrFun hc0 i
            exact sub_eq_zero.mp hci

end VKFormalIFTAux

/-- Proof of `VKFormalIFTStatement` (existence and modulo-`X ^ M` uniqueness of
formal power series lifts at a non-singular point). -/
theorem vk_formal_ift : VKFormalIFTStatement :=
  ⟨VKFormalIFTAux.vk_formal_lift, VKFormalIFTAux.vk_formal_lift_unique⟩

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

end
