import Mathlib

set_option maxHeartbeats 1600000

noncomputable section

open scoped BigOperators
open Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-!
# Ford §3: definitions and elementary counting lemmas

This module formalizes the shared objects of Ford, *Vinogradov's integral and
bounds for the Riemann zeta function* (Proc. LMS 85 (2002), arXiv:1910.08209),
§3 (Vinogradov's integral: complete systems), together with the elementary
counting lemmas of `VKSection3BasicStatement` used by the later cards of the
`M02D6C2A1CA` split (`NewtonBase`, `VandermondeLemma`, `PrimeDensity`,
`Lemma32Differencing`, `Lemma33Differencing`, `Lemma34Iteration`,
`Lemma35Iteration`, `DeficitDecay`, `Assembly`).

## Main definitions

* `VKCompleteCount s k P` — Ford's `J_{s,k}(P)` (the number of `2s`-tuples
  `1 ≤ x_i, y_i ≤ P` with `∑_i (x_i^j - y_i^j) = 0` for `1 ≤ j ≤ k`);
* `VKIdPoly k` — the system `Ψ_j(z) = z^j`, `1 ≤ j ≤ k` (type `(0,1)`);
* `VKPolyType k d T Ψ` — Ford's type `(d,T)`;
* `VKJacDet k d Ψ z` — `J_{k-d}(z;Ψ) = det(Ψ'_j(z_i))_{1≤i≤k-d, d+1≤j≤k}`;
* `VKCountK k s P Q Ψ q` — `K_s(P,Q;Ψ;q)` of (3.1);
* `VKCountL k s P Q Ψ p q r` — `L_s(P,Q;Ψ;p,q,r)` of (3.2);
* `VKPi x` — the prime counting function `π(x)`;
* `VKPhiCoef c j l` — the binomial coefficients `binom(j,l) c^{j-l}`, i.e. the
  `q = 1` instance of `binom(j,l) (qc)^{j-l}`;
* `VKPhiCoefQ q c j l` — the binomial coefficients `binom(j,l) (qc)^{j-l}` of the
  transformation `Φ_j(z) = ∑_l binom(j,l) Ψ_l(z) (qc)^{j-l}` of Ford Lemma 3.2
  (the printed display on p. 17 suppresses the factor `q^{j-l}`);
* `VKPhiFromPsi k q Ψ c` — the binomial transform `Ψ ↦ Φ` of Ford Lemma 3.2,
  which preserves the type `(d,T)` (`VKPhiFromPsi_polyType`);
* `VKPhiRec k r Δ j` — the recursion of Ford Lemma 3.4 for the `φ_J`
  (`VKPhiRec k r Δ j (j-i) = φ_i`);
* `VKJ k r Δ` — the maximal `j ≤ 9r/10` satisfying (3.8);
* `VKDelta0 k r Δ` — `δ₀(k,r,Δ)` of Lemma 3.4;
* `VKCn k η V Δ` — the constants `C_n` of Lemma 3.5;
* `VKVinogradovIntegralAuxStatement` — the pinned statement of the parent card.

## Main results

`vk_section3_basic : VKSection3BasicStatement` bundles the eight elementary
counting lemmas of the split plan.

`VKPhiFromPsi_polyType` shows that the binomial transform `Ψ ↦ Φ` of Ford
Lemma 3.2 preserves the type `(d,T)` (same value of `m`), so that
`J_{k-d}(z;Φ) = J_{k-d}(z;Ψ)` and the coprimality condition of (3.6) is
inherited from (3.5).
-/

/-! ### Ford's `J_{s,k}(P)` -/

/-- The complete Vinogradov integral count `J_{s,k}(P)` of Ford (1.3)–(1.4), (3.1):
the number of `2s`-tuples `1 ≤ x_i, y_i ≤ P` satisfying
`∑_i (x_i^j - y_i^j) = 0` for every `1 ≤ j ≤ k`. -/
def VKCompleteCount (s k P : ℕ) : ℕ :=
  Fintype.card { xy : (Fin s → Fin P) × (Fin s → Fin P) //
    ∀ j : Fin k, ∑ i : Fin s, ((xy.1 i).val + 1) ^ (j.val + 1) =
                   ∑ i : Fin s, ((xy.2 i).val + 1) ^ (j.val + 1) }

/-- The system `Ψ_j(z) = z^j`, `1 ≤ j ≤ k`, which is of type `(0,1)`. -/
def VKIdPoly (k : ℕ) : Fin k → Polynomial ℤ :=
  fun j => Polynomial.X ^ (j.val + 1)

/-- Ford's type `(d,T)` (p. 13): the `k`-tuple `Ψ = (Ψ_1, …, Ψ_k) ∈ ℤ[x]^k` is
of type `(d,T)` if `Ψ_j = 0` for `j ≤ d` and there is an integer `m ≥ 0` such
that, for every `j > d`, `Ψ_j` has degree `j-d` and leading coefficient
`(j!/(j-d)!) 2^m T`.

Here the index `j : Fin k` represents the polynomial `Ψ_{j.val+1}`. -/
def VKPolyType (k d : ℕ) (T : ℤ) (Ψ : Fin k → Polynomial ℤ) : Prop :=
  ∃ m : ℕ, ∀ j : Fin k,
    (j.val + 1 ≤ d → Ψ j = 0) ∧
      (d < j.val + 1 → (Ψ j).natDegree = j.val + 1 - d ∧
        (Ψ j).leadingCoeff =
          ((Nat.factorial (j.val + 1) / Nat.factorial (j.val + 1 - d) : ℕ) : ℤ) *
            2 ^ m * T)

/-- The Jacobian `J_{k-d}(z;Ψ) = det (Ψ'_j(z_i))_{1≤i≤k-d, d+1≤j≤k}` of Ford
Lemma 3.1. -/
def VKJacDet (k d : ℕ) (Ψ : Fin k → Polynomial ℤ) (z : Fin (k - d) → ℤ) : ℤ :=
  (Matrix.of fun (i l : Fin (k - d)) =>
    (Polynomial.derivative (Ψ ⟨d + l.val, by have := l.isLt; omega⟩)).eval (z i)).det

/-! ### The solution counts `K_s` and `L_s` -/

/-- The defining condition of Ford's `K_s(P,Q;Ψ;q)` (3.1): the number of
solutions of
`∑_{i=1}^k (Ψ_j(z_i) - Ψ_j(w_i)) + q^j ∑_{i=1}^s (x_i^j - y_i^j) = 0`
for `1 ≤ j ≤ k`, with `1 ≤ z_i, w_i ≤ N` and `1 ≤ x_i, y_i ≤ M`.

This is an auxiliary predicate; the count itself is `VKCountK`. -/
def VKCountKCond (k s N M : ℕ) (Ψ : Fin k → Polynomial ℤ) (q : ℕ)
    (t : ((Fin k → Fin N) × (Fin k → Fin N)) × ((Fin s → Fin M) × (Fin s → Fin M))) :
    Prop :=
  ∀ j : Fin k,
    (∑ i : Fin k, ((Ψ j).eval (((t.1.1 i).val + 1 : ℕ) : ℤ) -
                   (Ψ j).eval (((t.1.2 i).val + 1 : ℕ) : ℤ))) +
      (q : ℤ) ^ (j.val + 1) *
        (∑ i : Fin s, ((((t.2.1 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1) -
                       (((t.2.2 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1))) = 0

/-- Ford's `K_s(P,Q;Ψ;q)` (3.1): the number of solutions of
`∑_i (Ψ_j(z_i) - Ψ_j(w_i)) + q^j ∑_i (x_i^j - y_i^j) = 0` (`1 ≤ j ≤ k`) with
`1 ≤ z_i, w_i ≤ P` and `1 ≤ x_i, y_i ≤ Q`.  The real bounds `P, Q` are rounded
down: the `z_i, w_i` range over `Fin ⌊P⌋₊` and the `x_i, y_i` over `Fin ⌊Q⌋₊`. -/
def VKCountK (k s : ℕ) (P Q : ℝ) (Ψ : Fin k → Polynomial ℤ) (q : ℕ) : ℕ :=
  Fintype.card
    { t : ((Fin k → Fin ⌊P⌋₊) × (Fin k → Fin ⌊P⌋₊)) ×
          ((Fin s → Fin ⌊Q⌋₊) × (Fin s → Fin ⌊Q⌋₊)) //
      VKCountKCond k s ⌊P⌋₊ ⌊Q⌋₊ Ψ q t }

/-- The defining condition of Ford's `L_s(P,Q;Ψ;p,q,r)` (3.2): the number of
solutions of
`∑_{i=1}^k (Ψ_j(z_i) - Ψ_j(w_i)) + (pq)^j ∑_{i=1}^s (u_i^j - v_i^j) = 0`
for `1 ≤ j ≤ k`, with `1 ≤ z_i, w_i ≤ N`, `z_i ≡ w_i (mod p^r)` and
`1 ≤ u_i, v_i ≤ M`. -/
def VKCountLCond (k s N M : ℕ) (Ψ : Fin k → Polynomial ℤ) (p q r : ℕ)
    (t : ((Fin k → Fin N) × (Fin k → Fin N)) × ((Fin s → Fin M) × (Fin s → Fin M))) :
    Prop :=
  (∀ i : Fin k, ((t.1.1 i).val + 1) ≡ ((t.1.2 i).val + 1) [MOD p ^ r]) ∧
    ∀ j : Fin k,
      (∑ i : Fin k, ((Ψ j).eval (((t.1.1 i).val + 1 : ℕ) : ℤ) -
                     (Ψ j).eval (((t.1.2 i).val + 1 : ℕ) : ℤ))) +
        ((p * q : ℕ) : ℤ) ^ (j.val + 1) *
          (∑ i : Fin s, ((((t.2.1 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1) -
                         (((t.2.2 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1))) = 0

/-- Ford's `L_s(P,Q;Ψ;p,q,r)` (3.2): the number of solutions of
`∑_i (Ψ_j(z_i) - Ψ_j(w_i)) + (pq)^j ∑_i (u_i^j - v_i^j) = 0` (`1 ≤ j ≤ k`) with
`1 ≤ z_i, w_i ≤ P`, `z_i ≡ w_i (mod p^r)` and `1 ≤ u_i, v_i ≤ Q`.  The real
bounds `P, Q` are rounded down. -/
def VKCountL (k s : ℕ) (P Q : ℝ) (Ψ : Fin k → Polynomial ℤ) (p q r : ℕ) : ℕ :=
  Fintype.card
    { t : ((Fin k → Fin ⌊P⌋₊) × (Fin k → Fin ⌊P⌋₊)) ×
          ((Fin s → Fin ⌊Q⌋₊) × (Fin s → Fin ⌊Q⌋₊)) //
      VKCountLCond k s ⌊P⌋₊ ⌊Q⌋₊ Ψ p q r t }

/-! ### Auxiliary objects of Ford §§3.2–3.5 -/

/-- The prime counting function `π(x)` (evaluated at `⌊x⌋₊`). -/
def VKPi (x : ℝ) : ℕ := Nat.primeCounting ⌊x⌋₊

/-- The binomial coefficients `binom(j,l) c^{j-l}`: the `q = 1` instance of the
coefficients `binom(j,l) (qc)^{j-l}` of the transformation `Φ_j(z) =
∑_{l=0}^j binom(j,l) Ψ_l(z) (qc)^{j-l}` of Ford Lemma 3.2.  Ford's printed
display on p. 17 omits the factor `q^{j-l}`, which is legitimate only when
`q = 1`; the corrected coefficients are `VKPhiCoefQ`, and `VKPhiCoefQ_one`
reduces them to `VKPhiCoef` for `q = 1`. -/
def VKPhiCoef (c : ℤ) (j l : ℕ) : ℤ := (Nat.choose j l : ℤ) * c ^ (j - l)

/-! ### The binomial transform `Ψ ↦ Φ` of Ford Lemma 3.2 -/

/-- The binomial coefficients `binom(j,l) (qc)^{j-l}` of the transformation
`Φ_j(z) = ∑_{l=0}^j binom(j,l) Ψ_l(z) (qc)^{j-l}` of Ford Lemma 3.2 (p. 17).

Ford's printed display reads `Φ_j(z) = ∑_{l=0}^j binom(j,l) Ψ_l(z) c^{j-l}`, that
is, it suppresses the factor `q^{j-l}`; the printed formula is correct only for
`q = 1`.  Indeed, substituting `x_i = p u_i - c`, `y_i = p v_i - c` into (3.5)
and expanding with the binomial theorem gives

`q^j ∑_i (x_i^j - y_i^j) = (pq)^j ∑_i (u_i^j - v_i^j)
  + ∑_{l=1}^{j-1} binom(j,l) q^j p^l (-c)^{j-l} ∑_i (u_i^l - v_i^l)`,

so passing from (3.5) to (3.6) requires eliminating the equations with index
`l < j`; multiplying the `l`-th equation by `binom(j,l) q^{j-l}` kills every term
with index `m < j`, because

`∑_{l=m}^{j} binom(j,l) binom(l,m) (-1)^{l-m} = binom(j,m) (1-1)^{j-m} = 0`
for `m < j`,

while the term with `m = j` picks up the factor `binom(j,j) q^{j-j} = 1`.
Hence the correct triangular transform is
`Φ_j(z) = ∑_{l=1}^j binom(j,l) (qc)^{j-l} Ψ_l(z)`.  With the printed `q`-less
formula, (3.5) and (3.6) already disagree at `j = 2`. -/
def VKPhiCoefQ (q c : ℤ) (j l : ℕ) : ℤ := (Nat.choose j l : ℤ) * (q * c) ^ (j - l)

/-- The binomial transform of Ford Lemma 3.2:
`Φ_j(z) = ∑_{l=1}^{j} binom(j,l) (qc)^{j-l} Ψ_l(z)`.

The index `j : Fin k` represents the polynomial `Φ_{j.val+1}`, exactly as in
`VKPolyType`; the sum ranges over `l : Fin (j.val+1)`, i.e. over the polynomials
`Ψ_{l.val+1}` with `1 ≤ l.val+1 ≤ j.val+1`.  Since `Ψ_0 = 0` is understood in
Ford, the sum may as well start at `l = 0`.  The coefficient of the top term
`l.val = j.val` is `binom(j+1,j+1) (qc)^0 = 1`, so `Φ_j` and `Ψ_j` have the same
leading coefficient and `Φ` is of type `(d,T)` whenever `Ψ` is; see
`VKPhiFromPsi_polyType`. -/
def VKPhiFromPsi (k q : ℕ) (Ψ : Fin k → Polynomial ℤ) (c : ℤ) :
    Fin k → Polynomial ℤ :=
  fun j => ∑ l : Fin (j.val + 1),
    Polynomial.C (VKPhiCoefQ (q : ℤ) c (j.val + 1) (l.val + 1)) *
      Ψ (Fin.castLE (Nat.succ_le_of_lt j.isLt) l)

/-- Coefficients commute with finite sums. -/
private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ)
    (n : ℕ) : (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

/-- If among the summands `f i`, `i ∈ s`, the one indexed by `i₀` has strictly
largest degree, then the sum has the same degree and leading coefficient as
`f i₀`. -/
private lemma natDegree_sum_eq_of_unique_max {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial ℤ) (i₀ : ι) (hmem : i₀ ∈ s) (hne : f i₀ ≠ 0)
    (hlt : ∀ i ∈ s, i ≠ i₀ → (f i).natDegree < (f i₀).natDegree) :
    (∑ i ∈ s, f i).natDegree = (f i₀).natDegree ∧
      (∑ i ∈ s, f i).leadingCoeff = (f i₀).leadingCoeff := by
  have hle : (∑ i ∈ s, f i).natDegree ≤ (f i₀).natDegree := by
    refine Polynomial.natDegree_sum_le_of_forall_le s f ?_
    intro i hi
    rcases eq_or_ne i i₀ with rfl | hne'
    · exact le_rfl
    · exact (hlt i hi hne').le
  have hcoeff : (∑ i ∈ s, f i).coeff ((f i₀).natDegree) = (f i₀).leadingCoeff := by
    rw [coeff_finset_sum, Finset.sum_eq_single i₀]
    · rfl
    · intro b hb hne'
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (hlt b hb hne')
    · intro h
      exact absurd hmem h
  have hge : (f i₀).natDegree ≤ (∑ i ∈ s, f i).natDegree := by
    refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [hcoeff]
    exact Polynomial.leadingCoeff_ne_zero.mpr hne
  refine ⟨le_antisymm hle hge, ?_⟩
  unfold Polynomial.leadingCoeff
  rw [le_antisymm hle hge]
  exact hcoeff

/-- `VKPhiCoef` is exactly the `q = 1` instance of `VKPhiCoefQ`. -/
theorem VKPhiCoefQ_one (c : ℤ) (j l : ℕ) : VKPhiCoefQ 1 c j l = VKPhiCoef c j l := by
  simp [VKPhiCoefQ, VKPhiCoef, one_mul]

/-- The diagonal coefficient `binom(j,j) (qc)^0` equals `1`: the top term of the
transform `Ψ ↦ Φ` is `Ψ_j` itself. -/
theorem VKPhiCoefQ_self (q c : ℤ) (j : ℕ) : VKPhiCoefQ q c j j = 1 := by
  simp [VKPhiCoefQ]

/-- The transform is triangular: `VKPhiCoefQ q c j l = 0` for `l > j`. -/
theorem VKPhiCoefQ_eq_zero_of_lt (q c : ℤ) {j l : ℕ} (h : j < l) :
    VKPhiCoefQ q c j l = 0 := by
  simp [VKPhiCoefQ, Nat.choose_eq_zero_of_lt h]

/-- The corrected coefficient is `q^{j-l}` times the printed one. -/
theorem VKPhiCoefQ_pow_mul (q c : ℤ) (j l : ℕ) :
    VKPhiCoefQ q c j l = q ^ (j - l) * VKPhiCoef c j l := by
  simp [VKPhiCoefQ, VKPhiCoef, mul_pow]
  ring

/-- `Φ_j = 0` for `j + 1 ≤ d` as soon as `Ψ_i = 0` for `i + 1 ≤ d`. -/
theorem VKPhiFromPsi_eq_zero_of_le {k d q : ℕ} {Ψ : Fin k → Polynomial ℤ} {c : ℤ}
    (hΨ : ∀ i : Fin k, i.val + 1 ≤ d → Ψ i = 0) {j : Fin k} (hj : j.val + 1 ≤ d) :
    VKPhiFromPsi k q Ψ c j = 0 := by
  unfold VKPhiFromPsi
  refine Finset.sum_eq_zero fun l _ => ?_
  have h1 : l.val + 1 ≤ d := by have := l.isLt; omega
  rw [show Ψ (Fin.castLE (Nat.succ_le_of_lt j.isLt) l) = 0 from hΨ _ (by exact h1)]
  simp

/-- Ford Lemma 3.2 (p. 17): the leading coefficients of `Φ_j` and `Ψ_j` are
equal, hence `Φ = VKPhiFromPsi k q Ψ c` is of type `(d,T)` (with the same value
of `m`) whenever `Ψ` is.  Consequently `J_{k-d}(z;Φ) = J_{k-d}(z;Ψ)` and the
non-singularity condition in (3.6) is inherited from (3.5). -/
theorem VKPhiFromPsi_polyType {k d q : ℕ} {T : ℤ} {Ψ : Fin k → Polynomial ℤ} {c : ℤ}
    (hΨ : VKPolyType k d T Ψ) : VKPolyType k d T (VKPhiFromPsi k q Ψ c) := by
  obtain ⟨m, hm⟩ := hΨ
  refine ⟨m, fun j => ?_⟩
  have hjk : j.val + 1 ≤ k := Nat.succ_le_of_lt j.isLt
  have hterm : ∀ l : Fin (j.val + 1),
      ((l.val + 1 ≤ d → Ψ (Fin.castLE hjk l) = 0) ∧
        (d < l.val + 1 → (Ψ (Fin.castLE hjk l)).natDegree = l.val + 1 - d ∧
          (Ψ (Fin.castLE hjk l)).leadingCoeff =
            ((Nat.factorial (l.val + 1) / Nat.factorial (l.val + 1 - d) : ℕ) : ℤ) * 2 ^ m * T)) :=
    fun l => hm (Fin.castLE hjk l)
  have hunfold : VKPhiFromPsi k q Ψ c j =
      ∑ l : Fin (j.val + 1),
        Polynomial.C (VKPhiCoefQ (q : ℤ) c (j.val + 1) (l.val + 1)) * Ψ (Fin.castLE hjk l) := rfl
  by_cases hnd : j.val + 1 ≤ d
  · exact ⟨fun _ => VKPhiFromPsi_eq_zero_of_le (q := q) (c := c)
        (fun i hi => (hm i).1 hi) hnd, fun h => absurd h (by omega)⟩
  · have hdlt : d < j.val + 1 := by omega
    refine ⟨fun h => absurd h (by omega), fun _ => ?_⟩
    have hlastdeg :
        (Ψ (Fin.castLE hjk (⟨j.val, Nat.lt_succ_self j.val⟩ : Fin (j.val + 1)))).natDegree
          = j.val + 1 - d :=
      ((hterm ⟨j.val, Nat.lt_succ_self j.val⟩).2 hdlt).1
    have hlastne :
        Ψ (Fin.castLE hjk (⟨j.val, Nat.lt_succ_self j.val⟩ : Fin (j.val + 1))) ≠ 0 := by
      intro h0
      rw [h0] at hlastdeg
      simp at hlastdeg
      omega
    have hcoef : VKPhiCoefQ (q : ℤ) c (j.val + 1) (j.val + 1) = 1 := by
      simp [VKPhiCoefQ]
    have htop :
        (Polynomial.C (VKPhiCoefQ (q : ℤ) c (j.val + 1)
            ((⟨j.val, Nat.lt_succ_self j.val⟩ : Fin (j.val + 1)).val + 1)) *
          Ψ (Fin.castLE hjk (⟨j.val, Nat.lt_succ_self j.val⟩ : Fin (j.val + 1)))) =
        Ψ (Fin.castLE hjk (⟨j.val, Nat.lt_succ_self j.val⟩ : Fin (j.val + 1))) := by
      simp only [Fin.val_mk]
      rw [hcoef]
      simp
    have htermb : ∀ l : Fin (j.val + 1),
        (Polynomial.C (VKPhiCoefQ (q : ℤ) c (j.val + 1) (l.val + 1)) *
            Ψ (Fin.castLE hjk l)).natDegree ≤ l.val + 1 - d := by
      intro l
      by_cases hle : l.val + 1 ≤ d
      · rw [(hterm l).1 hle]
        simp
      · have h1 := ((hterm l).2 (by omega)).1
        calc (Polynomial.C (VKPhiCoefQ (q : ℤ) c (j.val + 1) (l.val + 1)) *
                Ψ (Fin.castLE hjk l)).natDegree
            ≤ (Polynomial.C (VKPhiCoefQ (q : ℤ) c (j.val + 1) (l.val + 1))).natDegree +
                (Ψ (Fin.castLE hjk l)).natDegree := Polynomial.natDegree_mul_le
          _ = 0 + (l.val + 1 - d) := by rw [Polynomial.natDegree_C, h1]
          _ = l.val + 1 - d := by ring
    have hunique : ∀ l ∈ (Finset.univ : Finset (Fin (j.val + 1))),
        l ≠ (⟨j.val, Nat.lt_succ_self j.val⟩ : Fin (j.val + 1)) →
        (Polynomial.C (VKPhiCoefQ (q : ℤ) c (j.val + 1) (l.val + 1)) *
            Ψ (Fin.castLE hjk l)).natDegree <
          (Polynomial.C (VKPhiCoefQ (q : ℤ) c (j.val + 1)
              ((⟨j.val, Nat.lt_succ_self j.val⟩ : Fin (j.val + 1)).val + 1)) *
            Ψ (Fin.castLE hjk (⟨j.val, Nat.lt_succ_self j.val⟩ : Fin (j.val + 1)))).natDegree := by
      intro l _ hne
      have hlt : l.val < j.val := by
        have h2 : l.val ≠ j.val := fun h => hne (Fin.ext h)
        have := l.isLt
        omega
      rw [htop, hlastdeg]
      have := htermb l
      omega
    have htopne :
        (Polynomial.C (VKPhiCoefQ (q : ℤ) c (j.val + 1)
            ((⟨j.val, Nat.lt_succ_self j.val⟩ : Fin (j.val + 1)).val + 1)) *
          Ψ (Fin.castLE hjk (⟨j.val, Nat.lt_succ_self j.val⟩ : Fin (j.val + 1)))) ≠ 0 := by
      rw [htop]
      exact hlastne
    obtain ⟨hdeg, hlc⟩ :=
      natDegree_sum_eq_of_unique_max Finset.univ
        (fun l => Polynomial.C (VKPhiCoefQ (q : ℤ) c (j.val + 1) (l.val + 1)) *
          Ψ (Fin.castLE hjk l))
        (⟨j.val, Nat.lt_succ_self j.val⟩ : Fin (j.val + 1)) (Finset.mem_univ _) htopne hunique
    rw [hunfold]
    refine ⟨?_, ?_⟩
    · rw [hdeg]
      simp only [Fin.val_mk]
      rw [htop, hlastdeg]
    · rw [hlc]
      simp only [Fin.val_mk]
      rw [htop]
      exact ((hterm ⟨j.val, Nat.lt_succ_self j.val⟩).2 hdlt).2

/-- The recursion of Ford Lemma 3.4 for the exponents `φ_J`:
`φ_j = 1/r` and
`φ_J = 1/(2r) + ((k^2+k+r^2-r+J^2-J-2Δ)/(4kr)) φ_{J+1}` for `1 ≤ J ≤ j-1`.

The value `VKPhiRec k r Δ j (j-i)` is `φ_i` for `1 ≤ i ≤ j`. -/
def VKPhiRec (k r : ℕ) (Δ : ℝ) (j : ℕ) : ℕ → ℝ
  | 0 => 1 / (r : ℝ)
  | n + 1 =>
      1 / (2 * (r : ℝ)) +
        (((k : ℝ) ^ 2 + (k : ℝ) + (r : ℝ) ^ 2 - (r : ℝ) +
            ((j - (n + 1) : ℕ) : ℝ) ^ 2 - ((j - (n + 1) : ℕ) : ℝ) - 2 * Δ) /
          (4 * (k : ℝ) * (r : ℝ))) * VKPhiRec k r Δ j n

/-- The maximal `j ≤ 9r/10` with `2 ≤ j` and
`(j-1)(j-2) ≤ 2Δ - (k-r)(k-r+1)` (Ford's (3.8)); it is `0` if no such `j`
exists. -/
def VKJ (k r : ℕ) (Δ : ℝ) : ℕ :=
  Nat.findGreatest
    (fun j => 2 ≤ j ∧ ((j - 1 : ℕ) : ℝ) * ((j - 2 : ℕ) : ℝ) ≤
      2 * Δ - ((k - r : ℕ) : ℝ) * ((k - r + 1 : ℕ) : ℝ))
    (9 * r / 10)

/-- `δ₀(k,r,Δ)`: the value `Δ' = Δ(1-φ_1) - k + (φ_1/2)(k^2+k+r^2-r)` coming
from Ford Lemma 3.4, where `j = VKJ k r Δ` is maximal satisfying (3.8) and
`φ_1 = VKPhiRec k r Δ j (j-1)`. -/
def VKDelta0 (k r : ℕ) (Δ : ℝ) : ℝ :=
  let j := VKJ k r Δ
  let φ1 := VKPhiRec k r Δ j (j - 1)
  Δ * (1 - φ1) - (k : ℝ) +
    (φ1 / 2) * ((k : ℝ) ^ 2 + (k : ℝ) + (r : ℝ) ^ 2 - (r : ℝ))

/-- The constants `C_n` of Ford Lemma 3.5: `C_1 = k!` and
`C_{n+1} = C_n max(k^{3k} η^{4kn+k^2}, V^{(k+1)(Δ_n - Δ_{n+1})})`. -/
def VKCn (k : ℕ) (η V : ℝ) (Δ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => (Nat.factorial k : ℝ)
  | n + 2 =>
      VKCn k η V Δ (n + 1) *
        max ((k : ℝ) ^ (3 * k) * η ^ ((4 * k * (n + 1) + k ^ 2 : ℕ) : ℝ))
          (V ^ (((k + 1 : ℕ) : ℝ) * (Δ (n + 1) - Δ (n + 2))))

/-- The verbatim copy of the pinned statement of the parent card
`M02D6C2A1CA` (the existential-constant weakening of Ford, Theorem 3, second
part). -/
def VKVinogradovIntegralAuxStatement : Prop :=
  ∃ ρ θ η : ℝ, 0 < ρ ∧ 0 < θ ∧ 0 < η ∧ η ≤ 0.001 ∧
    ∀ k : ℕ, 129 ≤ k →
      ∃ s : ℕ, (s : ℝ) ≤ ρ * (k : ℝ) ^ 2 ∧
        ∀ P : ℕ, 1 ≤ P →
          (VKCompleteCount s k P : ℝ) ≤
            (k : ℝ) ^ (θ * (k : ℝ) ^ 3) *
              (P : ℝ) ^ (2 * (s : ℝ) - (k : ℝ) * ((k : ℝ) + 1) / 2 +
                η * (k : ℝ) ^ 2)

/-! ### The eight elementary counting lemmas -/

/-- The diagonal solutions give `P^s ≤ J_{s,k}(P)`. -/
theorem VKCompleteCount_diag_lower (s k P : ℕ) :
    P ^ s ≤ VKCompleteCount s k P := by
  classical
  let f : (Fin s → Fin P) →
      { xy : (Fin s → Fin P) × (Fin s → Fin P) //
        ∀ j : Fin k, ∑ i : Fin s, ((xy.1 i).val + 1) ^ (j.val + 1) =
                       ∑ i : Fin s, ((xy.2 i).val + 1) ^ (j.val + 1) } :=
    fun x => ⟨(x, x), by intro j; rfl⟩
  have hf : Function.Injective f := by
    intro x y h
    have h1 := congrArg (fun t => t.1.1) h
    simpa [f] using h1
  have hcard := Fintype.card_le_of_injective f hf
  have hdom : Fintype.card (Fin s → Fin P) = P ^ s := by
    simp [Fintype.card_fun]
  rwa [hdom] at hcard

/-- The trivial upper bound `J_{s,k}(P) ≤ P^{2s}`. -/
theorem VKCompleteCount_trivial_upper (s k P : ℕ) :
    VKCompleteCount s k P ≤ P ^ (2 * s) := by
  classical
  have hcard : VKCompleteCount s k P ≤
      Fintype.card ((Fin s → Fin P) × (Fin s → Fin P)) :=
    Fintype.card_subtype_le _
  have h2 : Fintype.card ((Fin s → Fin P) × (Fin s → Fin P)) = P ^ (2 * s) := by
    rw [Fintype.card_prod]
    have h1 : Fintype.card (Fin s → Fin P) = P ^ s := by simp [Fintype.card_fun]
    rw [h1, two_mul, pow_add]
  rwa [h2] at hcard

/-- `J_{s,k}(P)` is monotone in `P`. -/
theorem VKCompleteCount_mono (s k : ℕ) {P P' : ℕ} (hPP' : P ≤ P') :
    VKCompleteCount s k P ≤ VKCompleteCount s k P' := by
  classical
  let g : (Fin s → Fin P) → (Fin s → Fin P') := fun x i => Fin.castLE hPP' (x i)
  have hgval : ∀ (x : Fin s → Fin P) (i : Fin s), (g x i).val = (x i).val := by
    intro x i; simp [g]
  let f : { xy : (Fin s → Fin P) × (Fin s → Fin P) //
        ∀ j : Fin k, ∑ i : Fin s, ((xy.1 i).val + 1) ^ (j.val + 1) =
                       ∑ i : Fin s, ((xy.2 i).val + 1) ^ (j.val + 1) } →
      { xy : (Fin s → Fin P') × (Fin s → Fin P') //
        ∀ j : Fin k, ∑ i : Fin s, ((xy.1 i).val + 1) ^ (j.val + 1) =
                       ∑ i : Fin s, ((xy.2 i).val + 1) ^ (j.val + 1) } :=
    fun t => ⟨(g t.1.1, g t.1.2), by
      intro j
      have h := t.2 j
      simpa only [hgval] using h⟩
  have hf : Function.Injective f := by
    intro t t' h
    have hval := congrArg Subtype.val h
    apply Subtype.ext
    apply Prod.ext
    · funext i
      apply Fin.ext
      have h1 : g t.1.1 = g t'.1.1 := congrArg Prod.fst hval
      have h2 := congrArg (fun x : Fin s → Fin P' => (x i).val) h1
      simpa [g] using h2
    · funext i
      apply Fin.ext
      have h1 : g t.1.2 = g t'.1.2 := congrArg Prod.snd hval
      have h2 := congrArg (fun x : Fin s → Fin P' => (x i).val) h1
      simpa [g] using h2
  exact Fintype.card_le_of_injective f hf

/-- The trivial bound `K_s(P,Q;Ψ;q) ≤ ⌊P⌋^{2k} ⌊Q⌋^{2s}`. -/
theorem VKCountK_trivial (k s : ℕ) (P Q : ℝ) (Ψ : Fin k → Polynomial ℤ) (q : ℕ) :
    VKCountK k s P Q Ψ q ≤ ⌊P⌋₊ ^ (2 * k) * ⌊Q⌋₊ ^ (2 * s) := by
  classical
  have hcard : VKCountK k s P Q Ψ q ≤
      Fintype.card (((Fin k → Fin ⌊P⌋₊) × (Fin k → Fin ⌊P⌋₊)) ×
                    ((Fin s → Fin ⌊Q⌋₊) × (Fin s → Fin ⌊Q⌋₊))) :=
    Fintype.card_subtype_le _
  have h2 : Fintype.card (((Fin k → Fin ⌊P⌋₊) × (Fin k → Fin ⌊P⌋₊)) ×
                    ((Fin s → Fin ⌊Q⌋₊) × (Fin s → Fin ⌊Q⌋₊)))
      = ⌊P⌋₊ ^ (2 * k) * ⌊Q⌋₊ ^ (2 * s) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod]
    simp only [Fintype.card_fun, Fintype.card_fin]
    have hp : ⌊P⌋₊ ^ k * ⌊P⌋₊ ^ k = ⌊P⌋₊ ^ (2 * k) := by
      rw [← pow_add, two_mul]
    have hq : ⌊Q⌋₊ ^ s * ⌊Q⌋₊ ^ s = ⌊Q⌋₊ ^ (2 * s) := by
      rw [← pow_add, two_mul]
    rw [hp, hq]
  rwa [h2] at hcard

/-- `K_s(P,P; z^j; 1) = J_{s+k,k}(P)`: with the identity system and `q = 1`,
the `k` `z`-variables and the `s` `x`-variables combine into a single complete
system of `k+s` variables. -/
theorem VKCountK_idPoly_eq (k s : ℕ) (P : ℝ) :
    VKCountK k s P P (VKIdPoly k) 1 = VKCompleteCount (s + k) k ⌊P⌋₊ := by
  classical
  rw [VKCountK, VKCompleteCount]
  -- The ambient equivalence combining `(z,w)` with `(x,y)` into `(k+s)`-tuples.
  let E : (((Fin k → Fin ⌊P⌋₊) × (Fin k → Fin ⌊P⌋₊)) ×
           ((Fin s → Fin ⌊P⌋₊) × (Fin s → Fin ⌊P⌋₊))) ≃
          ((Fin (s + k) → Fin ⌊P⌋₊) × (Fin (s + k) → Fin ⌊P⌋₊)) :=
    { toFun := fun t => (Fin.append t.2.1 t.1.1, Fin.append t.2.2 t.1.2)
      invFun := fun u =>
        ((fun i : Fin k => u.1 (Fin.natAdd s i), fun i : Fin k => u.2 (Fin.natAdd s i)),
         (fun i : Fin s => u.1 (Fin.castAdd k i), fun i : Fin s => u.2 (Fin.castAdd k i)))
      left_inv := by
        intro t
        apply Prod.ext
        · apply Prod.ext
          · funext i
            simp only [Fin.append_right]
          · funext i
            simp only [Fin.append_right]
        · apply Prod.ext
          · funext i
            simp only [Fin.append_left]
          · funext i
            simp only [Fin.append_left]
      right_inv := by
        intro u
        apply Prod.ext
        · exact Fin.append_castAdd_natAdd
        · exact Fin.append_castAdd_natAdd }
  have hiff : ∀ t : (((Fin k → Fin ⌊P⌋₊) × (Fin k → Fin ⌊P⌋₊)) ×
           ((Fin s → Fin ⌊P⌋₊) × (Fin s → Fin ⌊P⌋₊))),
      VKCountKCond k s ⌊P⌋₊ ⌊P⌋₊ (VKIdPoly k) 1 t ↔
        ∀ j : Fin k,
          ∑ i : Fin (s + k), ((Fin.append t.2.1 t.1.1 i).val + 1) ^ (j.val + 1) =
            ∑ i : Fin (s + k), ((Fin.append t.2.2 t.1.2 i).val + 1) ^ (j.val + 1) := by
    intro t
    constructor
    · intro h j
      have hh := h j
      simp only [VKCountKCond, VKIdPoly, Polynomial.eval_pow, Polynomial.eval_X,
        Nat.cast_one, one_pow, one_mul] at hh
      have hN : (∑ i : Fin s, ((t.2.1 i).val + 1) ^ (j.val + 1)) +
                (∑ i : Fin k, ((t.1.1 i).val + 1) ^ (j.val + 1)) =
                (∑ i : Fin s, ((t.2.2 i).val + 1) ^ (j.val + 1)) +
                (∑ i : Fin k, ((t.1.2 i).val + 1) ^ (j.val + 1)) := by
        apply Nat.cast_injective (R := ℤ)
        push_cast
        have h1 := hh
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at h1
        push_cast at h1
        linarith
      simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]
      exact hN
    · intro h
      unfold VKCountKCond
      intro j
      have hh := h j
      simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right] at hh
      have hhZ : (∑ i : Fin s, (((t.2.1 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1)) +
                 (∑ i : Fin k, (((t.1.1 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1)) =
                 (∑ i : Fin s, (((t.2.2 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1)) +
                 (∑ i : Fin k, (((t.1.2 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1)) := by
        have := congrArg (fun n : ℕ => (n : ℤ)) hh
        simpa using this
      simp only [VKIdPoly, Polynomial.eval_pow, Polynomial.eval_X, Nat.cast_one,
        one_pow, one_mul]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      linarith
  exact Fintype.card_congr (E.subtypeEquiv hiff)

/-- Taking `z = w` shows `⌊P⌋^k J_{s,k}(⌊Q⌋) ≤ K_s(P,Q;Ψ;q)` for every system
`Ψ` and every `q`. -/
theorem VKCountK_ge_diag (k s : ℕ) (P Q : ℝ) (Ψ : Fin k → Polynomial ℤ) (q : ℕ) :
    ⌊P⌋₊ ^ k * VKCompleteCount s k ⌊Q⌋₊ ≤ VKCountK k s P Q Ψ q := by
  classical
  let f : (Fin k → Fin ⌊P⌋₊) ×
          { xy : (Fin s → Fin ⌊Q⌋₊) × (Fin s → Fin ⌊Q⌋₊) //
            ∀ j : Fin k, ∑ i : Fin s, ((xy.1 i).val + 1) ^ (j.val + 1) =
                           ∑ i : Fin s, ((xy.2 i).val + 1) ^ (j.val + 1) } →
      { t : ((Fin k → Fin ⌊P⌋₊) × (Fin k → Fin ⌊P⌋₊)) ×
            ((Fin s → Fin ⌊Q⌋₊) × (Fin s → Fin ⌊Q⌋₊)) //
        VKCountKCond k s ⌊P⌋₊ ⌊Q⌋₊ Ψ q t } :=
    fun a => ⟨((a.1, a.1), a.2.1), by
      intro j
      have h := a.2.2 j
      have hcast : (∑ i : Fin s, (((a.2.1.1 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1)) =
                   (∑ i : Fin s, (((a.2.1.2 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1)) := by
        have := congrArg (fun n : ℕ => (n : ℤ)) h
        simpa using this
      have hsum : (∑ i : Fin s, ((((a.2.1.1 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1) -
                     (((a.2.1.2 i).val + 1 : ℕ) : ℤ) ^ (j.val + 1))) = 0 := by
        rw [Finset.sum_sub_distrib, hcast, sub_self]
      simp only [VKCountKCond]
      have hzero : (∑ i : Fin k, ((Ψ j).eval (((a.1 i).val + 1 : ℕ) : ℤ) -
                     (Ψ j).eval (((a.1 i).val + 1 : ℕ) : ℤ))) = 0 := by simp
      rw [hzero, hsum]
      simp⟩
  have hf : Function.Injective f := by
    intro a b h
    have hval := congrArg Subtype.val h
    apply Prod.ext
    · have h1 : a.1 = b.1 := congrArg (fun x => x.1.1) hval
      exact h1
    · apply Subtype.ext
      have h2 : a.2.1 = b.2.1 := congrArg Prod.snd hval
      exact h2
  have hcard := Fintype.card_le_of_injective f hf
  have hdom : Fintype.card ((Fin k → Fin ⌊P⌋₊) ×
          { xy : (Fin s → Fin ⌊Q⌋₊) × (Fin s → Fin ⌊Q⌋₊) //
            ∀ j : Fin k, ∑ i : Fin s, ((xy.1 i).val + 1) ^ (j.val + 1) =
                           ∑ i : Fin s, ((xy.2 i).val + 1) ^ (j.val + 1) })
      = ⌊P⌋₊ ^ k * VKCompleteCount s k ⌊Q⌋₊ := by
    rw [Fintype.card_prod]
    have h1 : Fintype.card (Fin k → Fin ⌊P⌋₊) = ⌊P⌋₊ ^ k := by
      simp [Fintype.card_fun]
    rw [h1]
    rfl
  rwa [hdom] at hcard

/-- `K_s(P,Q;Ψ;q)` is monotone in `Q`. -/
theorem VKCountK_mono (k s : ℕ) (P : ℝ) (Ψ : Fin k → Polynomial ℤ) (q : ℕ)
    {Q Q' : ℝ} (hQQ' : Q ≤ Q') :
    VKCountK k s P Q Ψ q ≤ VKCountK k s P Q' Ψ q := by
  classical
  have hmono : ⌊Q⌋₊ ≤ ⌊Q'⌋₊ := Nat.floor_mono hQQ'
  let κ : (Fin s → Fin ⌊Q⌋₊) → (Fin s → Fin ⌊Q'⌋₊) := fun x i => Fin.castLE hmono (x i)
  have hκ : ∀ (x : Fin s → Fin ⌊Q⌋₊) (i : Fin s), (κ x i).val = (x i).val := by
    intro x i; simp [κ]
  let f : { t : ((Fin k → Fin ⌊P⌋₊) × (Fin k → Fin ⌊P⌋₊)) ×
                ((Fin s → Fin ⌊Q⌋₊) × (Fin s → Fin ⌊Q⌋₊)) //
            VKCountKCond k s ⌊P⌋₊ ⌊Q⌋₊ Ψ q t } →
      { t : ((Fin k → Fin ⌊P⌋₊) × (Fin k → Fin ⌊P⌋₊)) ×
                ((Fin s → Fin ⌊Q'⌋₊) × (Fin s → Fin ⌊Q'⌋₊)) //
            VKCountKCond k s ⌊P⌋₊ ⌊Q'⌋₊ Ψ q t } :=
    fun t => ⟨((t.1.1.1, t.1.1.2), (κ t.1.2.1, κ t.1.2.2)), by
      intro j
      have h := t.2 j
      simp only [VKCountKCond, hκ]
      exact h⟩
  have hf : Function.Injective f := by
    intro t t' h
    have hval := congrArg Subtype.val h
    have h1 : ((t.1.1.1, t.1.1.2), (κ t.1.2.1, κ t.1.2.2)) =
              ((t'.1.1.1, t'.1.1.2), (κ t'.1.2.1, κ t'.1.2.2)) := hval
    apply Subtype.ext
    apply Prod.ext
    · apply Prod.ext
      · exact congrArg (fun x => x.1.1) h1
      · exact congrArg (fun x => x.1.2) h1
    · apply Prod.ext
      · funext i
        apply Fin.ext
        have hfst : κ t.1.2.1 = κ t'.1.2.1 := congrArg (fun x => x.2.1) h1
        have := congrArg (fun x : Fin s → Fin ⌊Q'⌋₊ => (x i).val) hfst
        simpa [κ] using this
      · funext i
        apply Fin.ext
        have hsnd : κ t.1.2.2 = κ t'.1.2.2 := congrArg (fun x => x.2.2) h1
        have := congrArg (fun x : Fin s → Fin ⌊Q'⌋₊ => (x i).val) hsnd
        simpa [κ] using this
  exact Fintype.card_le_of_injective f hf

/-- `L_s(P,Q;Ψ;p,q,r)` is monotone in `Q`. -/
theorem VKCountL_mono (k s : ℕ) (P : ℝ) (Ψ : Fin k → Polynomial ℤ) (p q r : ℕ)
    {Q Q' : ℝ} (hQQ' : Q ≤ Q') :
    VKCountL k s P Q Ψ p q r ≤ VKCountL k s P Q' Ψ p q r := by
  classical
  have hmono : ⌊Q⌋₊ ≤ ⌊Q'⌋₊ := Nat.floor_mono hQQ'
  let κ : (Fin s → Fin ⌊Q⌋₊) → (Fin s → Fin ⌊Q'⌋₊) := fun x i => Fin.castLE hmono (x i)
  have hκ : ∀ (x : Fin s → Fin ⌊Q⌋₊) (i : Fin s), (κ x i).val = (x i).val := by
    intro x i; simp [κ]
  let f : { t : ((Fin k → Fin ⌊P⌋₊) × (Fin k → Fin ⌊P⌋₊)) ×
                ((Fin s → Fin ⌊Q⌋₊) × (Fin s → Fin ⌊Q⌋₊)) //
            VKCountLCond k s ⌊P⌋₊ ⌊Q⌋₊ Ψ p q r t } →
      { t : ((Fin k → Fin ⌊P⌋₊) × (Fin k → Fin ⌊P⌋₊)) ×
                ((Fin s → Fin ⌊Q'⌋₊) × (Fin s → Fin ⌊Q'⌋₊)) //
            VKCountLCond k s ⌊P⌋₊ ⌊Q'⌋₊ Ψ p q r t } :=
    fun t => ⟨((t.1.1.1, t.1.1.2), (κ t.1.2.1, κ t.1.2.2)), by
      have ht := t.2
      simp only [VKCountLCond] at ht
      obtain ⟨hcong, heq⟩ := ht
      simp only [VKCountLCond]
      refine ⟨?_, ?_⟩
      · simpa using hcong
      · intro j
        have h := heq j
        simpa only [hκ] using h⟩
  have hf : Function.Injective f := by
    intro t t' h
    have hval := congrArg Subtype.val h
    have h1 : ((t.1.1.1, t.1.1.2), (κ t.1.2.1, κ t.1.2.2)) =
              ((t'.1.1.1, t'.1.1.2), (κ t'.1.2.1, κ t'.1.2.2)) := hval
    apply Subtype.ext
    apply Prod.ext
    · apply Prod.ext
      · exact congrArg (fun x => x.1.1) h1
      · exact congrArg (fun x => x.1.2) h1
    · apply Prod.ext
      · funext i
        apply Fin.ext
        have hfst : κ t.1.2.1 = κ t'.1.2.1 := congrArg (fun x => x.2.1) h1
        have := congrArg (fun x : Fin s → Fin ⌊Q'⌋₊ => (x i).val) hfst
        simpa [κ] using this
      · funext i
        apply Fin.ext
        have hsnd : κ t.1.2.2 = κ t'.1.2.2 := congrArg (fun x => x.2.2) h1
        have := congrArg (fun x : Fin s → Fin ⌊Q'⌋₊ => (x i).val) hsnd
        simpa [κ] using this
  exact Fintype.card_le_of_injective f hf

/-- The bundle of the eight elementary counting lemmas of Ford §3 used by the
`M02D6C2A1CA` split. -/
structure VKSection3BasicStatement : Prop where
  VKCompleteCount_diag_lower :
    ∀ s k P : ℕ, P ^ s ≤ VKCompleteCount s k P
  VKCompleteCount_trivial_upper :
    ∀ s k P : ℕ, VKCompleteCount s k P ≤ P ^ (2 * s)
  VKCompleteCount_mono :
    ∀ s k : ℕ, ∀ P P' : ℕ, P ≤ P' → VKCompleteCount s k P ≤ VKCompleteCount s k P'
  VKCountK_trivial :
    ∀ (k s : ℕ) (P Q : ℝ) (Ψ : Fin k → Polynomial ℤ) (q : ℕ),
      VKCountK k s P Q Ψ q ≤ ⌊P⌋₊ ^ (2 * k) * ⌊Q⌋₊ ^ (2 * s)
  VKCountK_idPoly_eq :
    ∀ (k s : ℕ) (P : ℝ),
      VKCountK k s P P (VKIdPoly k) 1 = VKCompleteCount (s + k) k ⌊P⌋₊
  VKCountK_ge_diag :
    ∀ (k s : ℕ) (P Q : ℝ) (Ψ : Fin k → Polynomial ℤ) (q : ℕ),
      ⌊P⌋₊ ^ k * VKCompleteCount s k ⌊Q⌋₊ ≤ VKCountK k s P Q Ψ q
  VKCountL_mono :
    ∀ (k s : ℕ) (P : ℝ) (Ψ : Fin k → Polynomial ℤ) (p q r : ℕ) (Q Q' : ℝ),
      Q ≤ Q' → VKCountL k s P Q Ψ p q r ≤ VKCountL k s P Q' Ψ p q r
  VKCountK_mono :
    ∀ (k s : ℕ) (P : ℝ) (Ψ : Fin k → Polynomial ℤ) (q : ℕ) (Q Q' : ℝ),
      Q ≤ Q' → VKCountK k s P Q Ψ q ≤ VKCountK k s P Q' Ψ q

theorem vk_section3_basic : VKSection3BasicStatement where
  VKCompleteCount_diag_lower := VKCompleteCount_diag_lower
  VKCompleteCount_trivial_upper := VKCompleteCount_trivial_upper
  VKCompleteCount_mono := VKCompleteCount_mono
  VKCountK_trivial := VKCountK_trivial
  VKCountK_idPoly_eq := VKCountK_idPoly_eq
  VKCountK_ge_diag := VKCountK_ge_diag
  VKCountL_mono := VKCountL_mono
  VKCountK_mono := VKCountK_mono

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
