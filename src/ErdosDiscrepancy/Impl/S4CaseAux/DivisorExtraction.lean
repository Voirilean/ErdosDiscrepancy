import ErdosDiscrepancy.Impl.S4CaseAux.Defs

noncomputable section

open scoped BigOperators Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-! # Ford Lemma 4.1 (`S₄` case): smooth-divisor extraction `S₄ ≤ T`

Implements the divisor-extraction step of Ford, *Vinogradov's integral and bounds for the
Riemann zeta function*, Proc. London Math. Soc. (3) 85 (2002), p. 34
(`docs/shared/notes/M02D6C2A1CBD-split-plan.md` §2.3 step 1).
-/

/-- Given a positive integer `a > Q` whose prime divisors are all `≤ R` (with `1 < Q`),
there exists a divisor `q ∣ a` with `Q < q ≤ Q * R`. -/
private theorem exists_dvd_between {Q R : ℝ} (hQ : 1 < Q) :
    ∀ a : ℕ, Q < (a : ℝ) → (∀ p : ℕ, p.Prime → p ∣ a → (p : ℝ) ≤ R) →
      ∃ q : ℕ, q ∣ a ∧ Q < (q : ℝ) ∧ (q : ℝ) ≤ Q * R := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro haQ haR
    by_cases hle : (a : ℝ) ≤ Q * R
    · exact ⟨a, dvd_rfl, haQ, hle⟩
    · push_neg at hle
      have ha1 : 1 < a := by
        have : (1 : ℝ) < (a : ℝ) := lt_trans hQ haQ
        exact_mod_cast this
      have ha_ne : a ≠ 0 := by omega
      let p := a.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpa : p ∣ a := Nat.minFac_dvd a
      have hpR : (p : ℝ) ≤ R := haR p hp hpa
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      let a' := a / p
      have ha'_mul : a' * p = a := Nat.div_mul_cancel hpa
      have ha'_lt : a' < a := Nat.div_lt_self (by omega) hp.one_lt
      have ha'_dvd : a' ∣ a := ⟨p, ha'_mul.symm⟩
      have ha'Q : Q < (a' : ℝ) := by
        have hmul : (a' : ℝ) * (p : ℝ) = (a : ℝ) := by exact_mod_cast ha'_mul
        have hQp : Q * (p : ℝ) ≤ Q * R := mul_le_mul_of_nonneg_left hpR (by linarith)
        have hlt : Q * (p : ℝ) < (a' : ℝ) * (p : ℝ) := by linarith
        exact lt_of_mul_lt_mul_right hlt hp_pos.le
      have ha'R : ∀ r : ℕ, r.Prime → r ∣ a' → (r : ℝ) ≤ R :=
        fun r hr hrd => haR r hr (dvd_trans hrd ha'_dvd)
      obtain ⟨q, hqa', hqQ, hqQR⟩ := ih a' ha'_lt ha'Q ha'R
      exact ⟨q, dvd_trans hqa' ha'_dvd, hqQ, hqQR⟩

/-- Reusable smooth-divisor extraction lemma: if `N ∈ C(P, R)`, `J ≠ 0`, and `¬ (N D(Q) J)`,
then `N = q * u` with `q ∈ C(QR, R)`, `q > Q`, `(q, |J|) = 1`, and `u ∈ C(P/q, R)`. -/
theorem exists_smooth_divisor_coprime {P R Q : ℝ} {N : ℕ} {J : ℤ}
    (hP : 0 < P) (hR : 1 < R) (hQ : 1 < Q)
    (hN : N ∈ VKSmoothSet P R) (hJ : J ≠ 0) (hnot : ¬ VKDvdRel Q N J) :
    ∃ q u : ℕ, q * u = N ∧ q ∈ VKSmoothSet (Q * R) R ∧ Q < (q : ℝ) ∧
      Nat.Coprime q J.natAbs ∧ u ∈ VKSmoothSet (P / (q : ℝ)) R := by
  obtain ⟨hN1, hNle, hNprimes⟩ := (mem_VKSmoothSet P R N).mp hN
  have hN_ne : N ≠ 0 := by omega
  have hJ_natAbs_ne : J.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hJ
  -- Split N = q_max * m into prime powers coprime to J.natAbs and dividing J.natAbs
  let S_cop := N.primeFactors.filter (fun p => ¬ p ∣ J.natAbs)
  let S_dvd := N.primeFactors.filter (fun p => p ∣ J.natAbs)
  let q_max := ∏ p ∈ S_cop, p ^ (N.factorization p)
  let m := ∏ p ∈ S_dvd, p ^ (N.factorization p)
  have hprod_eq : q_max * m = N := by
    have h1 : (∏ p ∈ N.primeFactors.filter (fun p => p ∣ J.natAbs), p ^ (N.factorization p)) *
        (∏ p ∈ N.primeFactors.filter (fun p => ¬ p ∣ J.natAbs), p ^ (N.factorization p)) =
        ∏ p ∈ N.primeFactors, p ^ (N.factorization p) :=
      Finset.prod_filter_mul_prod_filter_not N.primeFactors (fun p => p ∣ J.natAbs)
        (fun p => p ^ (N.factorization p))
    have h2 : ∏ p ∈ N.primeFactors, p ^ (N.factorization p) = N := by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.factorization_prod_pow_eq_self hN_ne
    dsimp only [q_max, m, S_cop, S_dvd]
    rw [mul_comm, h1, h2]
  have hqmax_dvd : q_max ∣ N := ⟨m, hprod_eq.symm⟩
  have hqmax_pos : 0 < q_max := by
    by_contra h0
    have hq0 : q_max = 0 := by omega
    rw [hq0, zero_mul] at hprod_eq
    exact hN_ne hprod_eq.symm
  have hm_ne : m ≠ 0 := by
    intro hm0
    rw [hm0, mul_zero] at hprod_eq
    exact hN_ne hprod_eq.symm
  have hN_div : N / q_max = m := by
    rw [← hprod_eq, Nat.mul_div_cancel_left m hqmax_pos]
  have hqmax_cop : Nat.Coprime q_max J.natAbs := by
    dsimp only [q_max]
    rw [Nat.coprime_prod_left_iff]
    intro p hp
    simp only [S_cop, Finset.mem_filter, Nat.mem_primeFactors] at hp
    exact (hp.1.1.coprime_iff_not_dvd.mpr hp.2).pow_left _
  have hm_ker : VKSqfreeKernel m ∣ VKSqfreeKernel J.natAbs := by
    rw [VKSqfreeKernel_dvd_iff hm_ne hJ_natAbs_ne]
    intro p hp hpm
    dsimp only [m] at hpm
    rw [hp.prime.dvd_finset_prod_iff] at hpm
    rcases hpm with ⟨r, hr, hpr⟩
    simp only [S_dvd, Finset.mem_filter, Nat.mem_primeFactors] at hr
    have hpr' : p ∣ r := hp.dvd_of_dvd_pow hpr
    have heq : p = r := (Nat.prime_dvd_prime_iff_eq hp hr.1.1).mp hpr'
    rw [heq]
    exact hr.2
  have hqmax_gt : Q < (q_max : ℝ) := by
    by_contra hle
    push_neg at hle
    apply hnot
    refine ⟨q_max, hqmax_dvd, hle, ?_⟩
    rw [hN_div]
    exact hm_ker
  have hqmax_R : ∀ p : ℕ, p.Prime → p ∣ q_max → (p : ℝ) ≤ R :=
    fun p hp hpd => (hNprimes p hp (dvd_trans hpd hqmax_dvd)).2
  obtain ⟨q, hqqmax, hqQ, hqQR⟩ := exists_dvd_between hQ q_max hqmax_gt hqmax_R
  have hq_dvd : q ∣ N := dvd_trans hqqmax hqmax_dvd
  have hq_pos : 0 < q := by
    have : (1 : ℝ) < (q : ℝ) := lt_trans hQ hqQ
    exact_mod_cast (show (0 : ℝ) < (q : ℝ) by linarith)
  let u := N / q
  have hqu : q * u = N := Nat.mul_div_cancel' hq_dvd
  have hu_pos : 1 ≤ u := Nat.pos_of_ne_zero fun hu0 => by
    rw [hu0, mul_zero] at hqu
    exact hN_ne hqu.symm
  have hq_smooth : q ∈ VKSmoothSet (Q * R) R := by
    rw [mem_VKSmoothSet]
    refine ⟨Nat.succ_le_of_lt hq_pos, Nat.le_floor hqQR, fun p hp hpd => hNprimes p hp (dvd_trans hpd hq_dvd)⟩
  have hq_cop : Nat.Coprime q J.natAbs := hqmax_cop.coprime_dvd_left hqqmax
  have hu_smooth : u ∈ VKSmoothSet (P / (q : ℝ)) R := by
    rw [mem_VKSmoothSet]
    refine ⟨hu_pos, ?_, fun p hp hpd => hNprimes p hp (dvd_trans hpd ⟨q, by rw [mul_comm, hqu]⟩)⟩
    have hN_le_P : (N : ℝ) ≤ P := le_trans (by exact_mod_cast hNle) (Nat.floor_le hP.le)
    have hqu_real : (q : ℝ) * (u : ℝ) = (N : ℝ) := by exact_mod_cast hqu
    have hq_rpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
    have hu_le : (u : ℝ) ≤ P / (q : ℝ) := by
      rw [le_div_iff₀ hq_rpos, mul_comm, hqu_real]
      exact hN_le_P
    exact Nat.le_floor hu_le
  exact ⟨q, u, hqu, hq_smooth, hqQ, hq_cop, hu_smooth⟩

/-- Splitting a sum over `Fin s` into the first `t` indices and the remaining `s - t` indices. -/
private theorem sum_fin_split {t s : ℕ} (hts : t ≤ s) (f : Fin s → ℕ) :
    ∑ idx : Fin s, f idx =
      (∑ a : Fin t, f ⟨a.1, by omega⟩) + (∑ i : Fin (s - t), f ⟨t + i.1, by omega⟩) := by
  have heq : t + (s - t) = s := Nat.add_sub_of_le hts
  let e : Fin (t + (s - t)) ≃ Fin s := finCongr heq
  rw [← Equiv.sum_comp e]
  rw [Fin.sum_univ_add]
  congr 1

/-- Smooth-divisor extraction bound `S₄ ≤ T` (Ford p. 34). -/
theorem vk_lemma41_s4_extract : VKLemma41S4ExtractStatement := by
  intro k h t s r η P R hyp
  obtain ⟨ht1, hs2, hr1, hP1, hR1, hη, hQ1, _, _, _, _, _⟩ :=
    vk_lemma41_s4_basic k h t s r η P R hyp
  rcases hyp with ⟨hh8, hhk, htk, hts, _, _, _, _, _, _⟩
  have hP0 : 0 < P := by linarith
  have hts_le : t ≤ s := by omega
  -- Define the map from S4 solutions to valid VKS4Tuple elements
  let S4Sol := { xy : (Fin s → VKSmoothSet P R) × (Fin s → VKSmoothSet P R) //
    (∀ j ∈ Finset.Icc h k,
      ∑ i : Fin s, ((xy.1 i : ℕ) ^ j) = ∑ i : Fin s, ((xy.2 i : ℕ) ^ j)) ∧
    ¬ VKClassS1 s P (fun i => (xy.1 i : ℕ)) (fun i => (xy.2 i : ℕ)) ∧
    ¬ VKClassS2 t s (fun i => (xy.1 i : ℕ)) (fun i => (xy.2 i : ℕ)) ∧
    ¬ VKExistsDvd k h t s r P (fun i => (xy.1 i : ℕ)) (fun i => (xy.2 i : ℕ)) }
  have hJ_ne : ∀ (w : S4Sol),
      VKJac41 h k t (fun a : Fin t => (w.1.1 ⟨a.1, by omega⟩ : ℕ)) ≠ 0 ∧
      VKJac41 h k t (fun a : Fin t => (w.1.2 ⟨a.1, by omega⟩ : ℕ)) ≠ 0 := by
    intro w
    have hnotS2 := w.2.2.2.1
    constructor
    · apply VKJac41_ne_zero (by omega) htk
      · intro a
        have hm := (mem_VKSmoothSet P R (w.1.1 ⟨a.1, by omega⟩ : ℕ)).mp (w.1.1 ⟨a.1, by omega⟩).2
        omega
      · intro a b hab
        by_contra hne
        apply hnotS2
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · exact ⟨⟨a.1, by omega⟩, ⟨b.1, by omega⟩, hlt, b.2, Or.inl hab⟩
        · exact ⟨⟨b.1, by omega⟩, ⟨a.1, by omega⟩, hgt, a.2, Or.inl hab.symm⟩
    · apply VKJac41_ne_zero (by omega) htk
      · intro a
        have hm := (mem_VKSmoothSet P R (w.1.2 ⟨a.1, by omega⟩ : ℕ)).mp (w.1.2 ⟨a.1, by omega⟩).2
        omega
      · intro a b hab
        by_contra hne
        apply hnotS2
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · exact ⟨⟨a.1, by omega⟩, ⟨b.1, by omega⟩, hlt, b.2, Or.inr hab⟩
        · exact ⟨⟨b.1, by omega⟩, ⟨a.1, by omega⟩, hgt, a.2, Or.inr hab.symm⟩
  have hextract_x : ∀ (w : S4Sol) (i : Fin (s - t)),
      ∃ q u : ℕ, q * u = (w.1.1 ⟨t + i.1, by omega⟩ : ℕ) ∧
        q ∈ VKS4WSupport r P R ∧
        Nat.Coprime q (VKJac41 h k t (fun a : Fin t => (w.1.1 ⟨a.1, by omega⟩ : ℕ))).natAbs ∧
        u ∈ VKSmoothSet (P / (q : ℝ)) R := by
    intro w i
    have hpref : VKPrefix s t (fun idx => (w.1.1 idx : ℕ)) =
        fun a : Fin t => (w.1.1 ⟨a.1, by omega⟩ : ℕ) := by
      funext a
      simp [VKPrefix, show (a : ℕ) < s by omega]
    have hnot_dvd : ¬ VKDvdRel (VKS4Q r P) (w.1.1 ⟨t + i.1, by omega⟩ : ℕ)
        (VKJac41 h k t (fun a : Fin t => (w.1.1 ⟨a.1, by omega⟩ : ℕ))) := by
      intro hd
      apply w.2.2.2.2
      refine ⟨⟨t + i.1, by omega⟩, by simp, Or.inl ?_⟩
      rw [hpref]
      exact hd
    obtain ⟨q, u, hqu, hqs, hqQ, hqcop, hus⟩ := exists_smooth_divisor_coprime hP0 hR1 hQ1
      (w.1.1 ⟨t + i.1, by omega⟩).2 (hJ_ne w).1 hnot_dvd
    refine ⟨q, u, hqu, ?_, hqcop, hus⟩
    simp only [VKS4WSupport, Finset.mem_filter]
    exact ⟨hqs, hqQ⟩
  have hextract_y : ∀ (w : S4Sol) (i : Fin (s - t)),
      ∃ p v : ℕ, p * v = (w.1.2 ⟨t + i.1, by omega⟩ : ℕ) ∧
        p ∈ VKS4WSupport r P R ∧
        Nat.Coprime p (VKJac41 h k t (fun a : Fin t => (w.1.2 ⟨a.1, by omega⟩ : ℕ))).natAbs ∧
        v ∈ VKSmoothSet (P / (p : ℝ)) R := by
    intro w i
    have hpref : VKPrefix s t (fun idx => (w.1.2 idx : ℕ)) =
        fun a : Fin t => (w.1.2 ⟨a.1, by omega⟩ : ℕ) := by
      funext a
      simp [VKPrefix, show (a : ℕ) < s by omega]
    have hnot_dvd : ¬ VKDvdRel (VKS4Q r P) (w.1.2 ⟨t + i.1, by omega⟩ : ℕ)
        (VKJac41 h k t (fun a : Fin t => (w.1.2 ⟨a.1, by omega⟩ : ℕ))) := by
      intro hd
      apply w.2.2.2.2
      refine ⟨⟨t + i.1, by omega⟩, by simp, Or.inr ?_⟩
      rw [hpref]
      exact hd
    obtain ⟨p, v, hpv, hps, hpQ, hpcop, hvs⟩ := exists_smooth_divisor_coprime hP0 hR1 hQ1
      (w.1.2 ⟨t + i.1, by omega⟩).2 (hJ_ne w).2 hnot_dvd
    refine ⟨p, v, hpv, ?_, hpcop, hvs⟩
    simp only [VKS4WSupport, Finset.mem_filter]
    exact ⟨hps, hpQ⟩
  let toTuple : S4Sol → { τ : VKS4Tuple t s r P R // τ.OK k h } := fun w =>
    let q_fn : Fin (s - t) → VKS4WSupport r P R := fun i =>
      ⟨(hextract_x w i).choose, (hextract_x w i).choose_spec.choose_spec.2.1⟩
    let u_fn : Fin (s - t) → VKSmoothSet P R := fun i =>
      let q := (hextract_x w i).choose
      let u := (hextract_x w i).choose_spec.choose
      have hu := (hextract_x w i).choose_spec.choose_spec.2.2.2
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
        have hqgt : VKS4Q r P < (q : ℝ) := (Finset.mem_filter.mp (q_fn i).2).2
        linarith
      ⟨u, VKSmoothSet_mono (div_le_self hP0.le hq1) hu⟩
    let p_fn : Fin (s - t) → VKS4WSupport r P R := fun i =>
      ⟨(hextract_y w i).choose, (hextract_y w i).choose_spec.choose_spec.2.1⟩
    let v_fn : Fin (s - t) → VKSmoothSet P R := fun i =>
      let p := (hextract_y w i).choose
      let v := (hextract_y w i).choose_spec.choose
      have hv := (hextract_y w i).choose_spec.choose_spec.2.2.2
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
        have hpgt : VKS4Q r P < (p : ℝ) := (Finset.mem_filter.mp (p_fn i).2).2
        linarith
      ⟨v, VKSmoothSet_mono (div_le_self hP0.le hp1) hv⟩
    ⟨{ x := fun a => w.1.1 ⟨a.1, by omega⟩
       y := fun a => w.1.2 ⟨a.1, by omega⟩
       q := q_fn
       p := p_fn
       u := u_fn
       v := v_fn }, by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro i
        exact (hextract_x w i).choose_spec.choose_spec.2.2.2
      · intro i
        exact (hextract_y w i).choose_spec.choose_spec.2.2.2
      · intro i
        exact (hextract_x w i).choose_spec.choose_spec.2.2.1
      · intro i
        exact (hextract_y w i).choose_spec.choose_spec.2.2.1
      · intro j hj
        have hsum := w.2.1 j hj
        rw [sum_fin_split hts_le, sum_fin_split hts_le] at hsum
        have hqu : ∀ i : Fin (s - t),
            ((q_fn i : ℕ) * (u_fn i : ℕ)) ^ j = (w.1.1 ⟨t + i.1, by omega⟩ : ℕ) ^ j := by
          intro i
          dsimp only [q_fn, u_fn]
          rw [(hextract_x w i).choose_spec.choose_spec.1]
        have hpv : ∀ i : Fin (s - t),
            ((p_fn i : ℕ) * (v_fn i : ℕ)) ^ j = (w.1.2 ⟨t + i.1, by omega⟩ : ℕ) ^ j := by
          intro i
          dsimp only [p_fn, v_fn]
          rw [(hextract_y w i).choose_spec.choose_spec.1]
        simp_rw [hqu, hpv]
        exact hsum⟩
  have hinj : Function.Injective toTuple := by
    intro w₁ w₂ hEq
    have hτ : (toTuple w₁).1 = (toTuple w₂).1 := congrArg Subtype.val hEq
    have hx : w₁.1.1 = w₂.1.1 := by
      funext idx
      apply Subtype.ext
      by_cases hlt : (idx : ℕ) < t
      · have h0 := congrFun (congrArg VKS4Tuple.x hτ) ⟨idx.1, hlt⟩
        exact congrArg Subtype.val h0
      · push_neg at hlt
        let i : Fin (s - t) := ⟨idx.1 - t, by omega⟩
        have hidx : (⟨t + i.1, by omega⟩ : Fin s) = idx := by
          ext; dsimp [i]; omega
        have hq := congrArg Subtype.val (congrFun (congrArg VKS4Tuple.q hτ) i)
        have hu := congrArg Subtype.val (congrFun (congrArg VKS4Tuple.u hτ) i)
        have h1 : ((toTuple w₁).1.q i : ℕ) * ((toTuple w₁).1.u i : ℕ) = (w₁.1.1 idx : ℕ) := by
          rw [← hidx]
          exact (hextract_x w₁ i).choose_spec.choose_spec.1
        have h2 : ((toTuple w₂).1.q i : ℕ) * ((toTuple w₂).1.u i : ℕ) = (w₂.1.1 idx : ℕ) := by
          rw [← hidx]
          exact (hextract_x w₂ i).choose_spec.choose_spec.1
        rw [← h1, ← h2, hq, hu]
    have hy : w₁.1.2 = w₂.1.2 := by
      funext idx
      apply Subtype.ext
      by_cases hlt : (idx : ℕ) < t
      · have h0 := congrFun (congrArg VKS4Tuple.y hτ) ⟨idx.1, hlt⟩
        exact congrArg Subtype.val h0
      · push_neg at hlt
        let i : Fin (s - t) := ⟨idx.1 - t, by omega⟩
        have hidx : (⟨t + i.1, by omega⟩ : Fin s) = idx := by
          ext; dsimp [i]; omega
        have hp := congrArg Subtype.val (congrFun (congrArg VKS4Tuple.p hτ) i)
        have hv := congrArg Subtype.val (congrFun (congrArg VKS4Tuple.v hτ) i)
        have h1 : ((toTuple w₁).1.p i : ℕ) * ((toTuple w₁).1.v i : ℕ) = (w₁.1.2 idx : ℕ) := by
          rw [← hidx]
          exact (hextract_y w₁ i).choose_spec.choose_spec.1
        have h2 : ((toTuple w₂).1.p i : ℕ) * ((toTuple w₂).1.v i : ℕ) = (w₂.1.2 idx : ℕ) := by
          rw [← hidx]
          exact (hextract_y w₂ i).choose_spec.choose_spec.1
        rw [← h1, ← h2, hp, hv]
    exact Subtype.ext (Prod.ext hx hy)
  unfold VKLemma41S4 VKSolAux VKLemma41T
  convert Fintype.card_le_of_injective toTuple hinj

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
