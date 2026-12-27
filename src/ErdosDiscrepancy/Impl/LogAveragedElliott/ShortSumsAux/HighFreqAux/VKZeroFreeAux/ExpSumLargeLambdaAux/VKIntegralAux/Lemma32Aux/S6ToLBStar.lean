import Mathlib
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.VKIntegralAux.Lemma32Aux.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.VKIntegralAux.WooleyLemma

/-!
# Ford Lemma 3.2, step 5, layer B: the congruence bound `|B*(m)|`

Ford, *Vinogradov's integral and bounds for the Riemann zeta function*
(arXiv:1910.08209), Lemma 3.2, pp. 17--18.  For a system `Φ` of type `(d,T)` this
module proves

`|B*(m)| ≤ (k-d)! · p^{((r-d-1)(r-d))/2 + rd}`,

i.e. the number of residue tuples `ζ ∈ (ZMod (p^r))^k` with nonsingular Jacobian
`J_{k-d}(ζ; Φ)` and prescribed power-sum congruences
`∑_i Φ_j(ζ_i) ≡ t_j  (mod p^{min(j+1,r)})` for all `1 ≤ j ≤ k`.

The proof is the one given by Ford.  Splitting off the last `d` coordinates and
choosing lifts of the target values modulo `p^r` leaves, for the first `k-d`
coordinates, a nonsingular diagonal system modulo `p^r`; Wooley's Lemma 2.4
(`vk_wooley_diagonal` in `...VKIntegralAux.WooleyLemma`) bounds each fibre by
`∏_j deg Φ_{d+1+j} = (k-d)!`.  The number of target lifts contributes
`p^{∑_{j<k-d}(r - min(d+j+1,r))} = p^{(r-d-1)(r-d)/2}` and the free tail
contributes `p^{rd}`.

The statement `VKBStarBoundStatement` carries the `letI : NeZero (p ^ r)` needed
to have the `Fintype` instance on `ZMod (p ^ r)` under the hypothesis
`hp : p.Prime`; this does not change the mathematical content.
-/


set_option maxHeartbeats 1600000
set_option linter.unusedVariables false

noncomputable section

open scoped BigOperators
open Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

private theorem vk_card_fibers {A : Type*} [Fintype A] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : A → ι) (t : Finset ι) (hsub : ∀ a, g a ∈ t) :
    Fintype.card A = ∑ κ ∈ t, Fintype.card {a : A // g a = κ} := by
  classical
  have hcard : Fintype.card A = ∑ κ : ι, Fintype.card {a : A // g a = κ} := by
    rw [Fintype.card_congr (Equiv.sigmaFiberEquiv g).symm, Fintype.card_sigma]
  rw [hcard]
  refine (Finset.sum_subset (Finset.subset_univ t) ?_).symm
  intro κ _ hκt
  rw [Fintype.card_eq_zero_iff]
  exact ⟨fun a => absurd (hsub a.1) (by rw [← a.2] at hκt; exact hκt)⟩


/-! ### Layer B: the congruence bound `|B*(m)| ≤ (k-d)! p^{(r-d-1)(r-d)/2 + rd}` -/

private theorem vk_prod_succ_eq_factorial (m : ℕ) :
    (∏ j : Fin m, (j.val + 1)) = Nat.factorial m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.coe_castSucc, Fin.val_last]
    rw [ih, Nat.factorial_succ, mul_comm]

private theorem vk_sum_r_sub_min (k d r : ℕ) (hdr : d + 1 ≤ r) (hrk : r ≤ k) :
    (∑ j : Fin (k - d), (r - min (d + j.val + 1) r)) = (r - d - 1) * (r - d) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => r - min (d + j + 1) r) (k - d)]
  have hle : r - d ≤ k - d := by omega
  have hsplit : ∑ j ∈ Finset.range (k - d), (r - min (d + j + 1) r) =
      ∑ j ∈ Finset.range (r - d), (r - min (d + j + 1) r) := by
    refine (Finset.sum_subset (Finset.range_mono hle) ?_).symm
    intro j hj hnot
    rw [Finset.mem_range] at hj hnot
    have hge : r ≤ d + j + 1 := by omega
    rw [Nat.min_eq_right hge, Nat.sub_self]
  rw [hsplit]
  have hterm : ∑ j ∈ Finset.range (r - d), (r - min (d + j + 1) r) =
      ∑ j ∈ Finset.range (r - d), ((r - d) - 1 - j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hmin : d + j + 1 ≤ r := by omega
    rw [Nat.min_eq_left hmin]
    omega
  rw [hterm]
  have hrefl : ∑ j ∈ Finset.range (r - d), ((r - d) - 1 - j) =
      ∑ j ∈ Finset.range (r - d), j := by
    exact Finset.sum_range_reflect (fun i => i) (r - d)
  rw [hrefl, Finset.sum_range_id, Nat.mul_comm]

private theorem vk_zmod_fiber_card {p s r : ℕ} (hp : p.Prime) (hsr : s ≤ r)
    (b : ZMod (p ^ s)) :
    letI : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
    letI : NeZero (p ^ s) := ⟨pow_ne_zero s hp.ne_zero⟩
    Fintype.card { v : ZMod (p ^ r) //
      ZMod.castHom (Nat.pow_dvd_pow p hsr) (ZMod (p ^ s)) v = b } ≤ p ^ (r - s) := by
  classical
  haveI : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  haveI : NeZero (p ^ s) := ⟨pow_ne_zero s hp.ne_zero⟩
  have hdiv : p ^ s ∣ p ^ r := Nat.pow_dvd_pow p hsr
  have hpow : p ^ s * p ^ (r - s) = p ^ r := by
    rw [← pow_add, Nat.add_sub_of_le hsr]
  have hps_pos : 0 < p ^ s := pow_pos hp.pos s
  let f : { v : ZMod (p ^ r) // ZMod.castHom hdiv (ZMod (p ^ s)) v = b } → Fin (p ^ (r - s)) :=
    fun v => ⟨v.1.val / p ^ s, by
      have hlt : v.1.val < p ^ s * p ^ (r - s) := by
        rw [hpow]
        exact ZMod.val_lt v.1
      exact Nat.div_lt_of_lt_mul hlt⟩
  have hf : Function.Injective f := by
    intro v w hvw
    apply Subtype.ext
    have hq : v.1.val / p ^ s = w.1.val / p ^ s := congrArg Fin.val hvw
    have hcast_eq : ZMod.castHom hdiv (ZMod (p ^ s)) v.1 =
        ZMod.castHom hdiv (ZMod (p ^ s)) w.1 := v.2.trans w.2.symm
    have hmod_v : (ZMod.castHom hdiv (ZMod (p ^ s)) v.1).val = v.1.val % p ^ s := by
      rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
    have hmod_w : (ZMod.castHom hdiv (ZMod (p ^ s)) w.1).val = w.1.val % p ^ s := by
      rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
    have hrem : v.1.val % p ^ s = w.1.val % p ^ s := by
      rw [← hmod_v, ← hmod_w, hcast_eq]
    have hval : v.1.val = w.1.val := by
      calc v.1.val = p ^ s * (v.1.val / p ^ s) + v.1.val % p ^ s := (Nat.div_add_mod _ _).symm
        _ = p ^ s * (w.1.val / p ^ s) + w.1.val % p ^ s := by rw [hq, hrem]
        _ = w.1.val := Nat.div_add_mod _ _
    exact ZMod.val_injective (p ^ r) hval
  calc Fintype.card { v : ZMod (p ^ r) // ZMod.castHom hdiv (ZMod (p ^ s)) v = b }
      ≤ Fintype.card (Fin (p ^ (r - s))) := Fintype.card_le_of_injective f hf
    _ = p ^ (r - s) := Fintype.card_fin _

private lemma vk_sum_fin_split {M : Type*} [AddCommMonoid M] (k d : ℕ) (hdk : d ≤ k)
    (f : Fin k → M) :
    (∑ i : Fin k, f i) =
      (∑ i : Fin (k - d), f ⟨i.val, by omega⟩) +
      (∑ l : Fin d, f ⟨k - d + l.val, by omega⟩) := by
  have hk : k = (k - d) + d := by omega
  let e : Fin ((k - d) + d) ≃ Fin k := Fin.castOrderIso hk.symm |>.toEquiv
  rw [← Equiv.sum_comp e f, Fin.sum_univ_add]
  congr 1

private theorem vk_bstar_bound_reduced (k d r p : ℕ) (T : ℤ) (Φ : Fin k → Polynomial ℤ)
    (hdr : d + 1 ≤ r) (hrk : r ≤ k) (hp : p.Prime) (hΦ : VKPolyType k d T Φ)
    (t : Fin k → ℤ) :
    letI : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
    let φ : Fin (k - d) → Polynomial ℤ := fun j => Φ ⟨d + j.val, by omega⟩
    Fintype.card
      { ζ : Fin k → ZMod (p ^ r) //
          (∀ j : Fin (k - d),
            ZMod.castHom (Nat.pow_dvd_pow p (min_le_right (d + j.val + 1) r))
              (ZMod (p ^ min (d + j.val + 1) r))
              (∑ i : Fin k, (((φ j).eval (((ζ i).val : ℕ) : ℤ) : ℤ) : ZMod (p ^ r))) =
              (t ⟨d + j.val, by omega⟩ : ZMod (p ^ min (d + j.val + 1) r))) ∧
          ¬ ((p : ℤ) ∣
            (Matrix.of fun (i l : Fin (k - d)) =>
              (Polynomial.derivative (φ l)).eval (((ζ ⟨i.val, by omega⟩).val : ℕ) : ℤ)).det) }
      ≤ Nat.factorial (k - d) * p ^ ((r - d - 1) * (r - d) / 2 + r * d) := by
  classical
  haveI : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  let φ : Fin (k - d) → Polynomial ℤ := fun j => Φ ⟨d + j.val, by omega⟩
  let BStar :=
    { ζ : Fin k → ZMod (p ^ r) //
        (∀ j : Fin (k - d),
          ZMod.castHom (Nat.pow_dvd_pow p (min_le_right (d + j.val + 1) r))
            (ZMod (p ^ min (d + j.val + 1) r))
            (∑ i : Fin k, (((φ j).eval (((ζ i).val : ℕ) : ℤ) : ℤ) : ZMod (p ^ r))) =
            (t ⟨d + j.val, by omega⟩ : ZMod (p ^ min (d + j.val + 1) r))) ∧
        ¬ ((p : ℤ) ∣
          (Matrix.of fun (i l : Fin (k - d)) =>
            (Polynomial.derivative (φ l)).eval (((ζ ⟨i.val, by omega⟩).val : ℕ) : ℤ)).det) }
  let Tail := Fin d → ZMod (p ^ r)
  let TargetFib := ∀ j : Fin (k - d),
    { v : ZMod (p ^ r) //
        ZMod.castHom (Nat.pow_dvd_pow p (min_le_right (d + j.val + 1) r))
          (ZMod (p ^ min (d + j.val + 1) r)) v =
          (t ⟨d + j.val, by omega⟩ : ZMod (p ^ min (d + j.val + 1) r)) }
  let π : BStar → Tail × TargetFib := fun ζ =>
    (fun l : Fin d => ζ.1 ⟨k - d + l.val, by omega⟩,
     fun j : Fin (k - d) =>
       ⟨∑ i : Fin k, (((φ j).eval (((ζ.1 i).val : ℕ) : ℤ) : ℤ) : ZMod (p ^ r)), ζ.2.1 j⟩)
  have hdeg : ∀ j : Fin (k - d), (φ j).natDegree = j.val + 1 := by
    intro j
    obtain ⟨m, hm⟩ := hΦ
    have hj : d < (⟨d + j.val, by omega⟩ : Fin k).val + 1 := by simp; omega
    have h1 := ((hm ⟨d + j.val, by omega⟩).2 hj).1
    dsimp [φ]
    rw [h1]
    simp only [Fin.val_mk]
    omega
  have hprod_deg : (∏ j : Fin (k - d), (φ j).natDegree) = Nat.factorial (k - d) := by
    have h1 : (∏ j : Fin (k - d), (φ j).natDegree) = ∏ j : Fin (k - d), (j.val + 1) :=
      Finset.prod_congr rfl fun j _ => hdeg j
    rw [h1, vk_prod_succ_eq_factorial]
  have hfiber_le : ∀ κ : Tail × TargetFib,
      Fintype.card { ζ : BStar // π ζ = κ } ≤ Nat.factorial (k - d) := by
    intro κ
    let tail := κ.1
    let targ := κ.2
    let mκ : Fin (k - d) → ZMod (p ^ r) := fun j =>
      (targ j).1 - ∑ l : Fin d, (((φ j).eval (((tail l).val : ℕ) : ℤ) : ℤ) : ZMod (p ^ r))
    let W := { z : Fin (k - d) → ZMod (p ^ r) //
      (∀ j : Fin (k - d),
        (∑ i : Fin (k - d), (((φ j).eval ((z i).val : ℕ) : ℤ) : ZMod (p ^ r))) = mκ j) ∧
      ¬ ((p : ℤ) ∣
        (Matrix.of fun (i l : Fin (k - d)) =>
          (Polynomial.derivative (φ l)).eval (((z i).val : ℕ) : ℤ)).det) }
    let head : { ζ : BStar // π ζ = κ } → W := fun ζ =>
      ⟨fun i => ζ.1.1 ⟨i.val, by omega⟩,
       ⟨fun j => by
          have htail : ∀ l : Fin d, ζ.1.1 ⟨k - d + l.val, by omega⟩ = tail l := fun l =>
            congrFun (congrArg Prod.fst ζ.2) l
          have htarg : (∑ i : Fin k, (((φ j).eval (((ζ.1.1 i).val : ℕ) : ℤ) : ℤ) : ZMod (p ^ r))) =
              (targ j).1 := by
            have h1 := congrFun (congrArg Prod.snd ζ.2) j
            exact congrArg Subtype.val h1
          have hsplit := vk_sum_fin_split k d (by omega)
            (fun i : Fin k => (((φ j).eval (((ζ.1.1 i).val : ℕ) : ℤ) : ℤ) : ZMod (p ^ r)))
          rw [hsplit] at htarg
          have htail_sum : (∑ l : Fin d,
              (((φ j).eval (((ζ.1.1 ⟨k - d + l.val, by omega⟩).val : ℕ) : ℤ) : ℤ) : ZMod (p ^ r))) =
              ∑ l : Fin d, (((φ j).eval (((tail l).val : ℕ) : ℤ) : ℤ) : ZMod (p ^ r)) := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [htail l]
          rw [htail_sum] at htarg
          dsimp [mκ]
          exact eq_sub_of_add_eq htarg,
        ζ.1.2.2⟩⟩
    have hhead_inj : Function.Injective head := by
      intro a b hab
      apply Subtype.ext
      apply Subtype.ext
      funext i
      by_cases hi : i.val < k - d
      · have h1 := congrFun (congrArg Subtype.val hab) ⟨i.val, hi⟩
        simpa [head] using h1
      · have ha_tail := congrFun (congrArg Prod.fst a.2) ⟨i.val - (k - d), by omega⟩
        have hb_tail := congrFun (congrArg Prod.fst b.2) ⟨i.val - (k - d), by omega⟩
        have hidx : (⟨k - d + (i.val - (k - d)), by omega⟩ : Fin k) = i := by
          ext; dsimp; omega
        dsimp [π] at ha_tail hb_tail
        rw [hidx] at ha_tail hb_tail
        exact ha_tail.trans hb_tail.symm
    have hwoo := vk_wooley_diagonal (k - d) φ p r mκ hp (by omega : 1 ≤ r)
    calc Fintype.card { ζ : BStar // π ζ = κ }
        ≤ Fintype.card W := Fintype.card_le_of_injective head hhead_inj
      _ ≤ ∏ j : Fin (k - d), (φ j).natDegree := hwoo
      _ = Nat.factorial (k - d) := hprod_deg
  have hcard_tail : Fintype.card Tail = p ^ (r * d) := by
    dsimp [Tail]
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul]
  have hcard_targets : Fintype.card TargetFib ≤ p ^ ((r - d - 1) * (r - d) / 2) := by
    dsimp [TargetFib]
    rw [Fintype.card_pi]
    calc (∏ j : Fin (k - d),
            Fintype.card { v : ZMod (p ^ r) //
              ZMod.castHom (Nat.pow_dvd_pow p (min_le_right (d + j.val + 1) r))
                (ZMod (p ^ min (d + j.val + 1) r)) v =
                (t ⟨d + j.val, by omega⟩ : ZMod (p ^ min (d + j.val + 1) r)) })
        ≤ ∏ j : Fin (k - d), p ^ (r - min (d + j.val + 1) r) := by
          refine Finset.prod_le_prod' fun j _ => ?_
          exact vk_zmod_fiber_card hp (min_le_right (d + j.val + 1) r) _
      _ = p ^ (∑ j : Fin (k - d), (r - min (d + j.val + 1) r)) := by
          rw [Finset.prod_pow_eq_pow_sum]
      _ = p ^ ((r - d - 1) * (r - d) / 2) := by
          rw [vk_sum_r_sub_min k d r hdr hrk]
  have hfib := vk_card_fibers π Finset.univ (fun _ => Finset.mem_univ _)
  calc Fintype.card BStar
      = ∑ κ : Tail × TargetFib, Fintype.card { ζ : BStar // π ζ = κ } := hfib
    _ ≤ ∑ _κ : Tail × TargetFib, Nat.factorial (k - d) :=
        Finset.sum_le_sum fun κ _ => hfiber_le κ
    _ = Fintype.card (Tail × TargetFib) * Nat.factorial (k - d) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ = Nat.factorial (k - d) * (Fintype.card TargetFib * Fintype.card Tail) := by
        rw [Fintype.card_prod]; ring
    _ ≤ Nat.factorial (k - d) * (p ^ ((r - d - 1) * (r - d) / 2) * p ^ (r * d)) := by
        rw [hcard_tail]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hcard_targets)
    _ = Nat.factorial (k - d) * p ^ ((r - d - 1) * (r - d) / 2 + r * d) := by
        rw [pow_add]


private lemma vk_zmod_congr_cast {p s r : ℕ} (hsr : s ≤ r) {a b : ℤ}
    (h : a ≡ b [ZMOD (p ^ s)]) :
    ZMod.castHom (Nat.pow_dvd_pow p hsr) (ZMod (p ^ s)) ((a : ZMod (p ^ r))) = (b : ZMod (p ^ s)) := by
  rw [map_intCast (ZMod.castHom (Nat.pow_dvd_pow p hsr) (ZMod (p ^ s))) a]
  exact (ZMod.intCast_eq_intCast_iff a b (p ^ s)).2 (by simpa using h)

def VKBStarBoundStatement : Prop :=
  forall (k d r : Nat) (T : Int) (Phi : Fin k -> Polynomial Int) (p : Nat) (t : Fin k -> Int),
    d + 1 <= r -> r <= k -> (hp : p.Prime) -> VKPolyType k d T Phi ->
    letI : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
    Fintype.card {zeta : Fin k -> ZMod (p ^ r) //
      (¬ ((p : Int) ∣ VKJacFirst k d Phi (fun i => (((zeta i).val : Nat) : Int)))) ∧
      (forall j : Fin k, (∑ i : Fin k, (Phi j).eval ((zeta i).val : Nat))
          ≡ t j [ZMOD p ^ (min (j.val + 1) r)])}
      <= Nat.factorial (k - d) * p ^ ((r - d - 1) * (r - d) / 2 + r * d)

theorem vk_bstar_bound : VKBStarBoundStatement := by
  classical
  intro k d r T Phi p t hdr hrk hp hPhi
  haveI : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  let φ : Fin (k - d) → Polynomial ℤ := fun j => Phi ⟨d + j.val, by omega⟩
  let TargetSet := {ζ : Fin k → ZMod (p ^ r) //
      (¬ ((p : ℤ) ∣ VKJacFirst k d Phi (fun i => (((ζ i).val : ℕ) : ℤ)))) ∧
      (∀ j : Fin k, (∑ i : Fin k, (Phi j).eval ((ζ i).val : ℕ))
          ≡ t j [ZMOD p ^ (min (j.val + 1) r)])}
  let RedSet := {ζ : Fin k → ZMod (p ^ r) //
      (∀ j : Fin (k - d),
        ZMod.castHom (Nat.pow_dvd_pow p (min_le_right (d + j.val + 1) r))
          (ZMod (p ^ min (d + j.val + 1) r))
          (∑ i : Fin k, (((φ j).eval (((ζ i).val : ℕ) : ℤ) : ℤ) : ZMod (p ^ r))) =
          (t ⟨d + j.val, by omega⟩ : ZMod (p ^ min (d + j.val + 1) r))) ∧
      ¬ ((p : ℤ) ∣
        (Matrix.of fun (i l : Fin (k - d)) =>
          (Polynomial.derivative (φ l)).eval (((ζ ⟨i.val, by omega⟩).val : ℕ) : ℤ)).det) }
  have hcard_le : Fintype.card TargetSet ≤ Fintype.card RedSet := by
    refine Fintype.card_le_of_injective
      (f := fun ζ : TargetSet => (⟨ζ.1, ?_⟩ : RedSet)) ?_
    · constructor
      · intro j
        let J : Fin k := ⟨d + j.val, by omega⟩
        have hJmod := ζ.2.2 J
        have hsumcast :
            (∑ i : Fin k, (((φ j).eval (((ζ.1 i).val : ℕ) : ℤ) : ℤ) : ZMod (p ^ r)))
              = (((∑ i : Fin k, (φ j).eval ((ζ.1 i).val : ℕ)) : ℤ) : ZMod (p ^ r)) := by
          rw [Int.cast_sum]
        rw [hsumcast]
        have hmod' : (∑ i : Fin k, (φ j).eval ((ζ.1 i).val : ℕ))
            ≡ t J [ZMOD p ^ (min (d + j.val + 1) r)] := by
          simpa [J, φ] using hJmod
        exact vk_zmod_congr_cast (p := p) (s := min (d + j.val + 1) r) (r := r)
          (min_le_right _ _) hmod'
      · have hJac : VKJacFirst k d Phi (fun i => (((ζ.1 i).val : ℕ) : ℤ))
            = (Matrix.of fun (i l : Fin (k - d)) =>
                (Polynomial.derivative (φ l)).eval (((ζ.1 ⟨i.val, by omega⟩).val : ℕ) : ℤ)).det := by
          simp [VKJacFirst, VKJacDet, φ]
        rw [← hJac]
        exact ζ.2.1
    · intro a b hab
      apply Subtype.ext
      exact congrArg (fun x : RedSet => (x : Fin k → ZMod (p ^ r))) hab
  have hred := vk_bstar_bound_reduced k d r p T Phi hdr hrk hp hPhi t
  have hmain : Fintype.card TargetSet ≤
      Nat.factorial (k - d) * p ^ ((r - d - 1) * (r - d) / 2 + r * d) := by
    calc Fintype.card TargetSet ≤ Fintype.card RedSet := hcard_le
      _ ≤ Nat.factorial (k - d) * p ^ ((r - d - 1) * (r - d) / 2 + r * d) := hred
  simpa only [TargetSet] using hmain

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
