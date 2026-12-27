import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.VKIntegralAux.Lemma32Aux.Defs
/-!
# Machine-checked counterexample to the pin of `FIX_M02D6C2A1CAE_S34B`

The statement `CXStatement` below is the **verbatim** statement pinned by the maintenance
card `FIX_M02D6C2A1CAE_S34B` (equivalently `VKS3ToS4Statement` of
`docs/shared/notes/M02D6C2A1CAE/S3ToS4.lean` as of 2026-12-27 morning):

```
def VKS3ToS4Statement : Prop :=
  forall (k s d : Nat) (P Q : Real) (T : Int) (Psi : Fin k -> Polynomial Int) (q p : Nat),
    d + 1 <= s -> d < p -> p.Prime -> 0 <= P -> 0 <= Q -> 1 <= q ->
    VKPolyType k d T Psi ->
    VKS3Count k s d P Q Psi q p <=
      Nat.factorial d * p ^ (2 * s - d) *
        ((Finset.range p).sup (fun c => VKS4Count k s d P Q Psi q p c))
```

**It is FALSE: the hypothesis `d <= k` (needed so that the equations of `VKCountKCond`
cover all power sums `1 <= j <= d` used by Ford's fibre `B_s(w)`) is missing.**

## The counterexample

`k = 0`, `s = 2`, `d = 1`, `P = 1`, `Q = 10`, `T = 1`, `Psi = ()` (the empty system),
`q = 1`, `p = 2`.  All hypotheses of the pin hold (`d + 1 = 2 <= s = 2`, `d = 1 < p = 2`,
`p = 2` prime, `0 <= P`, `0 <= Q`, `1 <= q`, and `VKPolyType 0 1 T Psi` is vacuous).
Since `k = 0`:

* the system `VKCountKCond` is empty (`forall j : Fin 0, ...` is vacuous);
* the Jacobian `VKJacFirst 0 1 Psi z` is the determinant of the `0 x 0` matrix, i.e. `1`,
  which is not divisible by `p = 2`;

hence `VKS3Count 0 2 1 1 10 Psi 1 2 = ⌊10⌋^4 = 10000` (lemma `vk_s3_k0`), while
`VKS4Count 0 2 1 1 10 Psi 1 2 c = ⌊(10+c)/2⌋^4 = 625` for `c = 0, 1` (lemma `vk_s4_k0`).
Therefore the right-hand side equals `1! * 2^(4-1) * 625 = 5000 < 10000`
(theorem `cx0_counterexample`).

The failure is structural and has an infinite family: for any `k < d` with `d < p`,
`Psi = 0`, `q = 1`, `P = 1` and `Q` large, the left-hand side grows like `Q^(2s-k)` while
the right-hand side grows like `d! * p^(k-d) * Q^(2s-k)`; since `d! < p^d`, the ratio tends
to `p^(d-k)/d! > 1` when `d >= 2` (e.g. `k = 1, d = 2, p = 3`: `p^(d-k)/d! = 3/2`;
explicit finite case `k = 1, s = 3, d = 2, P = 1, Q = 6, Psi = (0), q = 1, p = 3`:
`S_3 = 4332 > 3240 = 2! * 3^4 * 20`).

## The fix

Add the hypothesis `d <= k` (Ford's own Lemma 3.2 has `d <= r - 1 <= k - 1`, so the
application `VKLemma32Statement` always satisfies it).  With `d <= k` every power sum
`1 <= j <= d` is among the `k` equations of `VKCountKCond`, the fibre decomposition
`S_3 = sum_w ||sum_{c in B_s(w)} n_c||^2` of `docs/shared/notes/M02D6C2A1CAE/S3ToS4-proofplan.md`
goes through verbatim, and the corrected statement is
`docs/shared/notes/M02D6C2A1CAE/S3ToS4.lean`.

This file is a *document*, not a mainline module: it is not imported anywhere.  It depends
only on `propext`, `Classical.choice` and `Quot.sound`; no `sorry`, no `native_decide`,
no extra axiom.

-/

set_option maxRecDepth 1000000

set_option maxHeartbeats 1600000

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-- The statement pinned by card `FIX_M02D6C2A1CAE_S34B` (quoted verbatim). -/
def CXStatement : Prop :=
  ∀ (k s d : ℕ) (P Q : ℝ) (T : ℤ) (Ψ : Fin k → Polynomial ℤ) (q p : ℕ),
    d + 1 ≤ s → d < p → p.Prime → 0 ≤ P → 0 ≤ Q → 1 ≤ q →
    VKPolyType k d T Ψ →
    VKS3Count k s d P Q Ψ q p ≤
      Nat.factorial d * p ^ (2 * s - d) *
        ((Finset.range p).sup (fun c => VKS4Count k s d P Q Ψ q p c))

/-- The empty system `Ψ : Fin 0 → Polynomial ℤ` (for `k = 0`). -/
def CXPsi0 : Fin 0 → Polynomial ℤ := fun i => i.elim0

lemma cx0_polyType (d : ℕ) (T : ℤ) : VKPolyType 0 d T CXPsi0 :=
  ⟨0, fun j => j.elim0⟩

lemma cx0_jac (Ψ : Fin 0 → Polynomial ℤ) (z : Fin 0 → ℤ) :
    VKJacFirst 0 1 Ψ z = 1 := by
  simp [VKJacFirst, VKJacDet]

/-- For `k = 0` and `p ≥ 2`, `S_3` is simply `⌊Q⌋^(2s)`: the system of equations is
empty and the Jacobian is the determinant of the `0 × 0` matrix, i.e. `1`. -/
lemma vk_s3_k0 (s : ℕ) (P Q : ℝ) (Ψ : Fin 0 → Polynomial ℤ) (q p : ℕ) (hp : 1 < p) :
    VKS3Count 0 s 1 P Q Ψ q p = ⌊Q⌋₊ ^ (2 * s) := by
  classical
  unfold VKS3Count
  have hall : ∀ t : ((Fin 0 → Fin ⌊P⌋₊) × (Fin 0 → Fin ⌊P⌋₊)) ×
      ((Fin s → Fin ⌊Q⌋₊) × (Fin s → Fin ⌊Q⌋₊)),
      VKCountKCond 0 s ⌊P⌋₊ ⌊Q⌋₊ Ψ q t ∧
        ¬ (p : ℤ) ∣ VKJacFirst 0 1 Ψ (fun i => (((t.1.1 i).val + 1 : ℕ) : ℤ)) *
          VKJacFirst 0 1 Ψ (fun i => (((t.1.2 i).val + 1 : ℕ) : ℤ)) := by
    intro t
    constructor
    · intro j
      exact j.elim0
    · rw [cx0_jac Ψ _, cx0_jac Ψ _]
      have hp1 : ¬ (p : ℤ) ∣ (1 : ℤ) := by
        intro h
        have h2 : p ∣ 1 := Int.natCast_dvd.mp (by simpa using h)
        exact absurd (Nat.le_of_dvd (by norm_num) h2) (by omega)
      simpa using hp1
  have e : {t : ((Fin 0 → Fin ⌊P⌋₊) × (Fin 0 → Fin ⌊P⌋₊)) ×
      ((Fin s → Fin ⌊Q⌋₊) × (Fin s → Fin ⌊Q⌋₊)) //
      VKCountKCond 0 s ⌊P⌋₊ ⌊Q⌋₊ Ψ q t ∧
        ¬ (p : ℤ) ∣ VKJacFirst 0 1 Ψ (fun i => (((t.1.1 i).val + 1 : ℕ) : ℤ)) *
          VKJacFirst 0 1 Ψ (fun i => (((t.1.2 i).val + 1 : ℕ) : ℤ))} ≃
      ((Fin 0 → Fin ⌊P⌋₊) × (Fin 0 → Fin ⌊P⌋₊)) ×
      ((Fin s → Fin ⌊Q⌋₊) × (Fin s → Fin ⌊Q⌋₊)) := Equiv.subtypeUnivEquiv hall
  refine (Fintype.card_congr e).trans ?_
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, pow_zero, one_mul]
  rw [show 2 * s = s + s by omega, pow_add]

/-- For `k = 0` and `p ≥ 2`, `S_4(c,p)` is simply `⌊(Q+c)/p⌋^(2s)`. -/
lemma vk_s4_k0 (s : ℕ) (P Q : ℝ) (Ψ : Fin 0 → Polynomial ℤ) (q p c : ℕ) (hp : 1 < p) :
    VKS4Count 0 s 1 P Q Ψ q p c = ⌊(Q + (c : ℝ)) / (p : ℝ)⌋₊ ^ (2 * s) := by
  classical
  unfold VKS4Count
  have hall : ∀ t : ((Fin 0 → Fin ⌊P⌋₊) × (Fin 0 → Fin ⌊P⌋₊)) ×
      ((Fin s → Fin ⌊(Q + (c : ℝ)) / (p : ℝ)⌋₊) × (Fin s → Fin ⌊(Q + (c : ℝ)) / (p : ℝ)⌋₊)),
      VKS4Cond 0 s 1 P Ψ q p c (N := ⌊(Q + (c : ℝ)) / (p : ℝ)⌋₊) t := by
    intro t
    unfold VKS4Cond
    constructor
    · rw [cx0_jac Ψ _, cx0_jac Ψ _]
      have hp1 : ¬ (p : ℤ) ∣ (1 : ℤ) := by
        intro h
        have h2 : p ∣ 1 := Int.natCast_dvd.mp (by simpa using h)
        exact absurd (Nat.le_of_dvd (by norm_num) h2) (by omega)
      simpa using hp1
    · intro j
      exact j.elim0
  have e : {t : ((Fin 0 → Fin ⌊P⌋₊) × (Fin 0 → Fin ⌊P⌋₊)) ×
      ((Fin s → Fin ⌊(Q + (c : ℝ)) / (p : ℝ)⌋₊) × (Fin s → Fin ⌊(Q + (c : ℝ)) / (p : ℝ)⌋₊)) //
      VKS4Cond 0 s 1 P Ψ q p c (N := ⌊(Q + (c : ℝ)) / (p : ℝ)⌋₊) t} ≃
      ((Fin 0 → Fin ⌊P⌋₊) × (Fin 0 → Fin ⌊P⌋₊)) ×
      ((Fin s → Fin ⌊(Q + (c : ℝ)) / (p : ℝ)⌋₊) × (Fin s → Fin ⌊(Q + (c : ℝ)) / (p : ℝ)⌋₊)) :=
    Equiv.subtypeUnivEquiv hall
  refine (Fintype.card_congr e).trans ?_
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, pow_zero, one_mul]
  rw [show 2 * s = s + s by omega, pow_add]

theorem cx0_counterexample : ¬ CXStatement := by
  intro h
  have hyps : (1 + 1 ≤ (2 : ℕ)) ∧ (1 < (2 : ℕ)) ∧ Nat.Prime 2 ∧ (0 : ℝ) ≤ 1 ∧
      (0 : ℝ) ≤ 10 ∧ (1 : ℕ) ≤ 1 := by
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have h1 := h 0 2 1 1 10 1 CXPsi0 1 2 hyps.1 hyps.2.1 hyps.2.2.1 hyps.2.2.2.1 hyps.2.2.2.2.1
    hyps.2.2.2.2.2 (cx0_polyType 1 1)
  have h3 : VKS3Count 0 2 1 1 10 CXPsi0 1 2 = 10000 := by
    have h := vk_s3_k0 2 1 10 CXPsi0 1 2 (by norm_num : 1 < 2)
    have h10 : ⌊(10:ℝ)⌋₊ = 10 := by simp
    rw [h, h10]
    norm_num
  have h4 : ∀ c < 2, VKS4Count 0 2 1 1 10 CXPsi0 1 2 c = 625 := by
    intro c hc
    have h := vk_s4_k0 2 1 10 CXPsi0 1 2 c (by norm_num : 1 < 2)
    rw [h]
    have hc' : c = 0 ∨ c = 1 := by omega
    rcases hc' with rfl | rfl
    · norm_num
    · have h11 : ⌊(10 + ((1:ℕ) : ℝ)) / ((2:ℕ) : ℝ)⌋₊ = 5 := by
        have hle : (5:ℝ) ≤ (10 + ((1:ℕ) : ℝ)) / ((2:ℕ) : ℝ) := by norm_num
        have hlt : (10 + ((1:ℕ) : ℝ)) / ((2:ℕ) : ℝ) < 6 := by norm_num
        exact le_antisymm (Nat.le_of_lt_succ (Nat.floor_lt (by norm_num) |>.mpr hlt))
          (Nat.le_floor hle)
      rw [h11]
      norm_num
  have hsup : (Finset.range 2).sup (fun c => VKS4Count 0 2 1 1 10 CXPsi0 1 2 c) = 625 := by
    have hset : (Finset.range 2) = ({0, 1} : Finset ℕ) := by decide
    rw [hset]
    simp [h4 0 (by norm_num), h4 1 (by norm_num)]
  rw [h3, hsup] at h1
  norm_num at h1

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
