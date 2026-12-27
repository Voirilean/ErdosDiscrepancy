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
* `VKPhiCoef c j l` — the binomial coefficients `binom(j,l) c^{j-l}` of the
  transformation `Φ_j(z) = ∑_l binom(j,l) Ψ_l(z) c^{j-l}`;
* `VKPhiRec k r Δ j` — the recursion of Ford Lemma 3.4 for the `φ_J`
  (`VKPhiRec k r Δ j (j-i) = φ_i`);
* `VKJ k r Δ` — the maximal `j ≤ 9r/10` satisfying (3.8);
* `VKDelta0 k r Δ` — `δ₀(k,r,Δ)` of Lemma 3.4;
* `VKCn k η V Δ` — the constants `C_n` of Lemma 3.5;
* `VKVinogradovIntegralAuxStatement` — the pinned statement of the parent card.

## Main results

`vk_section3_basic : VKSection3BasicStatement` bundles the eight elementary
counting lemmas of the split plan.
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

/-- The binomial coefficients `binom(j,l) c^{j-l}` appearing in the
transformation `Φ_j(z) = ∑_{l=0}^j binom(j,l) Ψ_l(z) c^{j-l}` of Ford Lemma
3.2. -/
def VKPhiCoef (c : ℤ) (j l : ℕ) : ℤ := (Nat.choose j l : ℤ) * c ^ (j - l)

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
