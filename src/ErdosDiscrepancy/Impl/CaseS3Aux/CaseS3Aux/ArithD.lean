import ErdosDiscrepancy.Impl.CaseS3Aux.CaseS3Aux.Defs

noncomputable section
open scoped BigOperators Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

private lemma VKSmoothSet_ne_zero {P R : ℝ} {n : ℕ} (hn : n ∈ VKSmoothSet P R) : n ≠ 0 := by
  have h := (mem_VKSmoothSet P R n).mp hn
  omega

private lemma case3_kernel_mem_Gset {P R : ℝ} {w : ℕ}
    (hw : w ∈ VKSmoothSet P R) :
    VKSqfreeKernel w ∈ VKCase3Gset P R := by
  classical
  rw [mem_VKCase3Gset]
  obtain ⟨hw1, hwP, hwp⟩ := (mem_VKSmoothSet P R w).mp hw
  have hw_pos : 0 < w := by omega
  have hg_dvd : VKSqfreeKernel w ∣ w := VKSqfreeKernel_dvd w
  have hg_pos : 0 < VKSqfreeKernel w := VKSqfreeKernel_pos w
  have hg_le : VKSqfreeKernel w ≤ w := Nat.le_of_dvd hw_pos hg_dvd
  refine ⟨?_, VKSqfreeKernel_squarefree w⟩
  rw [mem_VKSmoothSet]
  refine ⟨by omega, le_trans hg_le hwP, ?_⟩
  intro p hp hpd
  exact hwp p hp (dvd_trans hpd hg_dvd)

private def case3Wfiber (P R : ℝ) (g : ℕ) : Finset ℕ :=
  (VKSmoothSet P R).filter (fun w => VKSqfreeKernel w = g)

private lemma case3_num_le_card_mul_fiber (P R : ℝ) (r g : ℕ) :
    VKCase3Num P R r g ≤
      (VKSmoothSet (P ^ ((1 : ℝ) / (r : ℝ))) R).card * (case3Wfiber P R g).card := by
  classical
  unfold VKCase3Num
  calc (VKCase3DWSet P R r g).card
      ≤ (VKSmoothSet (P ^ ((1 : ℝ) / (r : ℝ))) R ×ˢ case3Wfiber P R g).card := by
        apply Finset.card_le_card
        intro dw hdw
        rw [VKCase3DWSet] at hdw
        rw [Finset.mem_filter] at hdw
        obtain ⟨hprod, hker, -⟩ := hdw
        rw [Finset.mem_product] at hprod
        exact Finset.mem_product.mpr ⟨hprod.1, Finset.mem_filter.mpr ⟨hprod.2, hker⟩⟩
    _ = _ := Finset.card_product _ _

private lemma test_prod_factorization_nat {m : ℕ} (hm : m ≠ 0) :
    m = ∏ p ∈ m.primeFactors, p ^ (m.factorization p) := by
  have h := Nat.factorization_prod_pow_eq_self hm
  rw [Finsupp.prod] at h
  rw [Nat.support_factorization] at h
  exact h.symm

private lemma test_prod_factorization_real {m : ℕ} (hm : m ≠ 0) :
    (m : ℝ) = ∏ p ∈ m.primeFactors, (p : ℝ) ^ (m.factorization p) := by
  have h := test_prod_factorization_nat hm
  exact_mod_cast h

private lemma smooth_factorization_sum_le_floor {P R η : ℝ} (hη : 0 < η) (hP : 1 < P)
    (hR : R = P ^ η) {m : ℕ} (hm : m ∈ VKSmoothSet P R) :
    ∑ p ∈ m.primeFactors, m.factorization p ≤ Nat.floor (2 / η) := by
  classical
  obtain ⟨hm1, hmfloor, hmprime⟩ := (mem_VKSmoothSet P R m).mp hm
  have hm_ne : m ≠ 0 := by omega
  have hmP : (m : ℝ) ≤ P := by
    have h1 : (m : ℝ) ≤ (⌊P⌋₊ : ℝ) := by exact_mod_cast hmfloor
    have hP0 : 0 ≤ P := by linarith
    exact le_trans h1 (Nat.floor_le hP0)
  have hPpos : 0 < P := by linarith
  have hR1 : 1 < R := by
    rw [hR]
    exact Real.one_lt_rpow hP hη
  have hRpos : 0 < R := by linarith
  rw [Nat.le_floor_iff (by positivity : (0 : ℝ) ≤ 2 / η)]
  by_contra hlt
  push_neg at hlt
  have hOmega_pos : (0 : ℝ) < (∑ p ∈ m.primeFactors, m.factorization p : ℕ) := by
    have h2 : (0:ℝ) < 2 / η := by positivity
    exact lt_trans h2 hlt
  have hne_empty : m.primeFactors.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    have hm1' : m = 1 := by
      have := test_prod_factorization_nat hm_ne
      rw [hempty] at this
      simpa using this
    rw [hm1'] at hOmega_pos
    simp at hOmega_pos
  -- strict product inequality
  have hprod_lt : ∏ p ∈ m.primeFactors, (Real.sqrt R) ^ (m.factorization p) <
      ∏ p ∈ m.primeFactors, (p : ℝ) ^ (m.factorization p) := by
    refine Finset.prod_lt_prod_of_nonempty (f := fun p => (Real.sqrt R) ^ (m.factorization p))
      (g := fun p => (p : ℝ) ^ (m.factorization p)) ?_ ?_ hne_empty
    · intro p hp
      exact pow_pos (Real.sqrt_pos.mpr hRpos) _
    · intro p hp
      have hp_mem := Nat.mem_primeFactors.mp hp
      obtain ⟨hp_prime, hp_dvd, -⟩ := hp_mem
      have hsqrt_lt_p : Real.sqrt R < (p : ℝ) := (hmprime p hp_prime hp_dvd).1
      have hsqrt_nonneg : (0:ℝ) ≤ Real.sqrt R := Real.sqrt_nonneg R
      have hfac_ne : m.factorization p ≠ 0 := by
        exact ne_of_gt (hp_prime.factorization_pos_of_dvd hm_ne hp_dvd)
      exact pow_lt_pow_left₀ hsqrt_lt_p hsqrt_nonneg hfac_ne
  have hprod_rhs : ∏ p ∈ m.primeFactors, (p : ℝ) ^ (m.factorization p) = (m : ℝ) :=
    (test_prod_factorization_real hm_ne).symm
  have hprod_lhs : ∏ p ∈ m.primeFactors, (Real.sqrt R) ^ (m.factorization p) =
      (Real.sqrt R) ^ (∑ p ∈ m.primeFactors, m.factorization p) := by
    rw [Finset.prod_pow_eq_pow_sum]
  have hm_gt_sqrt : (Real.sqrt R) ^ (∑ p ∈ m.primeFactors, m.factorization p) < (m : ℝ) := by
    rw [← hprod_lhs, ← hprod_rhs]
    exact hprod_lt
  -- show sqrtR ^ Omega ≥ P
  have hΩ_ge : (1:ℝ) ≤ η * ((∑ p ∈ m.primeFactors, m.factorization p : ℕ) : ℝ) / 2 := by
    have h2 : (2:ℝ) < η * ((∑ p ∈ m.primeFactors, m.factorization p : ℕ) : ℝ) := by
      have h := mul_lt_mul_of_pos_right hlt hη
      have h2' : ((2:ℝ) / η) * η = 2 := by field_simp
      rw [h2'] at h
      nlinarith
    linarith
  have hsqrt_pow_eq : (Real.sqrt R) ^ (∑ p ∈ m.primeFactors, m.factorization p) =
      P ^ (η * ((∑ p ∈ m.primeFactors, m.factorization p : ℕ) : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (R ^ (1 / 2 : ℝ)) (∑ p ∈ m.primeFactors, m.factorization p)]
    rw [← Real.rpow_mul (le_of_lt hRpos) (1 / 2 : ℝ) ((∑ p ∈ m.primeFactors, m.factorization p : ℕ) : ℝ)]
    rw [hR]
    rw [← Real.rpow_mul (le_of_lt hPpos) η ((1 / 2 : ℝ) * ((∑ p ∈ m.primeFactors, m.factorization p : ℕ) : ℝ))]
    congr 1
    ring
  have hpow_ge_P : P ≤ (Real.sqrt R) ^ (∑ p ∈ m.primeFactors, m.factorization p) := by
    rw [hsqrt_pow_eq]
    have h := Real.rpow_le_rpow_of_exponent_le (le_of_lt hP) hΩ_ge
    rwa [Real.rpow_one] at h
  linarith

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

private def compPref {n : ℕ} (u : Fin n → ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, if h : i < n then u ⟨i, h⟩ else 0

private lemma compPref_succ {n : ℕ} (u : Fin n → ℕ) {k : ℕ} (hk : k < n) :
    compPref u (k + 1) = compPref u k + u ⟨k, hk⟩ := by
  unfold compPref
  rw [Finset.sum_range_succ]
  simp [hk]

private lemma compPref_strictMono {n : ℕ} (u : Fin n → ℕ) (hu : ∀ i, 1 ≤ u i) :
    StrictMono (fun k : Fin n => compPref u (k.1 + 1)) := by
  intro a b hab
  rw [Fin.lt_def] at hab
  have hle : a.1 + 1 ≤ b.1 := by omega
  set f : ℕ → ℕ := fun i => if h : i < n then u ⟨i, h⟩ else 0 with hf
  have hsplit := Finset.sum_range_add_sum_Ico f (by omega : a.1 + 1 ≤ b.1 + 1)
  have hb_mem : b.1 ∈ Finset.Ico (a.1 + 1) (b.1 + 1) :=
    Finset.mem_Ico.mpr ⟨hle, Nat.lt_succ_self _⟩
  have hpos : 0 < ∑ i ∈ Finset.Ico (a.1 + 1) (b.1 + 1), f i := by
    refine Finset.sum_pos' (fun i _ => Nat.zero_le _) ⟨b.1, hb_mem, ?_⟩
    have hbn : b.1 < n := b.2
    simp only [hf, dif_pos hbn]
    exact hu b
  simp only [compPref]
  change ∑ i ∈ Finset.range (a.1 + 1), f i < ∑ i ∈ Finset.range (b.1 + 1), f i
  rw [← hsplit]
  omega

private lemma eq_of_compPref_eq {n : ℕ} {u v : Fin n → ℕ}
    (h : ∀ k : Fin n, compPref u (k.1 + 1) = compPref v (k.1 + 1)) : u = v := by
  funext i
  have key : ∀ k (hk : k < n), u ⟨k, hk⟩ = v ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      cases k with
      | zero =>
        have h0 := h ⟨0, hk⟩
        have h0' : u ⟨0, hk⟩ = v ⟨0, hk⟩ := by
          simpa [compPref, hk] using h0
        exact h0'
      | succ k =>
        have hk' : k < n := by omega
        have h1 := h ⟨k + 1, hk⟩
        rw [compPref_succ u (k := k + 1) hk, compPref_succ v (k := k + 1) hk] at h1
        have heq := h ⟨k, hk'⟩
        rw [heq] at h1
        exact Nat.add_left_cancel h1
  exact key i.1 i.2

private lemma choose_le_two_pow (M n : ℕ) : M.choose n ≤ 2 ^ M := by
  by_cases hM : M = 0
  · subst hM
    by_cases hn : n = 0
    · subst hn; simp
    · rw [Nat.choose_eq_zero_of_lt (by omega : 0 < n)]
      simp
  · exact le_of_lt (Nat.choose_le_two_pow M n (by omega))

private lemma card_pos_sum_le (n M : ℕ) :
    (Finset.univ.filter (fun u : Fin n → Fin (M + 1) =>
      (∀ i, 1 ≤ (u i : ℕ)) ∧ ∑ i, (u i : ℕ) ≤ M)).card ≤ 2 ^ M := by
  classical
  let S : Finset (Fin n → Fin (M + 1)) :=
    Finset.univ.filter (fun u : Fin n → Fin (M + 1) =>
      (∀ i, 1 ≤ (u i : ℕ)) ∧ ∑ i, (u i : ℕ) ≤ M)
  let img : (Fin n → Fin (M + 1)) → Finset ℕ := fun u =>
    Finset.univ.image (fun k : Fin n =>
      compPref (fun i => (u i : ℕ)) (k.1 + 1))
  have hmem : ∀ u ∈ S, img u ∈ Finset.powersetCard n (Finset.Icc 1 M) := by
    intro u hu
    have hu' : u ∈ S := hu
    rw [Finset.mem_filter] at hu'
    obtain ⟨-, hu1, hu2⟩ := hu'
    rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨k, -, rfl⟩ := hx
      rw [Finset.mem_Icc]
      constructor
      · unfold compPref
        set f : ℕ → ℕ := fun i => if h : i < n then (u ⟨i, h⟩ : ℕ) else 0 with hf
        change 1 ≤ ∑ i ∈ Finset.range (k.1 + 1), f i
        have hk_mem : k.1 ∈ Finset.range (k.1 + 1) :=
          Finset.mem_range.mpr (Nat.lt_succ_self _)
        have hsingle := Finset.single_le_sum (f := f) (fun i _ => Nat.zero_le _) hk_mem
        have hfk : f k.1 = (u k : ℕ) := by simp [hf, k.2]
        have hu_k : 1 ≤ (u k : ℕ) := hu1 k
        omega
      · unfold compPref
        set f : ℕ → ℕ := fun i => if h : i < n then (u ⟨i, h⟩ : ℕ) else 0 with hf
        change ∑ i ∈ Finset.range (k.1 + 1), f i ≤ M
        have hle_range : k.1 + 1 ≤ n := Nat.succ_le_of_lt k.2
        have h1 : ∑ i ∈ Finset.range (k.1 + 1), f i ≤ ∑ i ∈ Finset.range n, f i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle_range)
            (fun i _ _ => Nat.zero_le _)
        have h2 : ∑ i ∈ Finset.range n, f i = ∑ j : Fin n, (u j : ℕ) := by
          rw [← Fin.sum_univ_eq_sum_range f n]
          apply Finset.sum_congr rfl
          intro j _
          simp [hf, j.2]
        exact le_trans (le_trans h1 (le_of_eq h2)) hu2
    · have hinj : Function.Injective (fun k : Fin n =>
          compPref (fun i => (u i : ℕ)) (k.1 + 1)) :=
        (compPref_strictMono (fun i => (u i : ℕ)) hu1).injective
      rw [Finset.card_image_of_injective _ hinj]
      simp
  have hinjS : Set.InjOn img S := by
    intro u hu v hv huv
    have hu' : u ∈ S := hu
    have hv' : v ∈ S := hv
    rw [Finset.mem_filter] at hu' hv'
    have hu1 : ∀ i, 1 ≤ (u i : ℕ) := hu'.2.1
    have hv1 : ∀ i, 1 ≤ (v i : ℕ) := hv'.2.1
    have hcu : (img u).card = n := (Finset.mem_powersetCard.mp (hmem u hu)).2
    have hcv : (img v).card = n := (Finset.mem_powersetCard.mp (hmem v hv)).2
    have hmono_u : StrictMono (fun k : Fin n => compPref (fun i => (u i : ℕ)) (k.1 + 1)) :=
      compPref_strictMono _ hu1
    have hmono_v : StrictMono (fun k : Fin n => compPref (fun i => (v i : ℕ)) (k.1 + 1)) :=
      compPref_strictMono _ hv1
    have hfsu : ∀ k : Fin n, compPref (fun i => (u i : ℕ)) (k.1 + 1) ∈ img u := by
      intro k
      exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
    have hfsv : ∀ k : Fin n, compPref (fun i => (v i : ℕ)) (k.1 + 1) ∈ img v := by
      intro k
      exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
    have hu_eq := Finset.orderEmbOfFin_unique (s := img u) hcu hfsu hmono_u
    have hv_eq := Finset.orderEmbOfFin_unique (s := img v) hcv hfsv hmono_v
    have hpref : ∀ k : Fin n,
        compPref (fun i => (u i : ℕ)) (k.1 + 1) =
          compPref (fun i => (v i : ℕ)) (k.1 + 1) := by
      intro k
      have hord : (img u).orderEmbOfFin hcu k = (img v).orderEmbOfFin hcv k := by
        have hcast : ∀ (s t : Finset ℕ) (hs : s.card = n) (ht : t.card = n), s = t →
            s.orderEmbOfFin hs k = t.orderEmbOfFin ht k := by
          intro s t hs ht hst
          cases hst
          rfl
        exact hcast (img u) (img v) hcu hcv huv
      calc compPref (fun i => (u i : ℕ)) (k.1 + 1)
          = (img u).orderEmbOfFin hcu k := congrFun hu_eq k
        _ = (img v).orderEmbOfFin hcv k := hord
        _ = compPref (fun i => (v i : ℕ)) (k.1 + 1) := (congrFun hv_eq k).symm
    have hfun : (fun i => (u i : ℕ)) = (fun i => (v i : ℕ)) :=
      eq_of_compPref_eq (fun k => hpref k)
    funext i
    apply Fin.ext
    exact congrFun hfun i
  have hcard := Finset.card_le_card_of_injOn img hmem hinjS
  have hpow : (Finset.powersetCard n (Finset.Icc 1 M)).card = M.choose n := by
    rw [Finset.card_powersetCard, Nat.card_Icc, Nat.add_sub_cancel]
  rw [hpow] at hcard
  exact le_trans hcard (choose_le_two_pow M n)

private lemma case3Wfiber_primeFactors_eq {P R : ℝ} {g w : ℕ}
    (hw : w ∈ case3Wfiber P R g) :
    w.primeFactors = g.primeFactors := by
  classical
  rw [case3Wfiber, Finset.mem_filter] at hw
  obtain ⟨hwC, hker⟩ := hw
  obtain ⟨hw1, -, hwp⟩ := (mem_VKSmoothSet P R w).mp hwC
  have hw_ne : w ≠ 0 := by omega
  have hg_ne : g ≠ 0 := by
    rw [← hker]
    exact (VKSqfreeKernel_pos w).ne'
  ext p
  rw [Nat.mem_primeFactors, Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hpd, -⟩
    have hpg : p ∣ g := by
      rw [← hker]
      exact (prime_dvd_VKSqfreeKernel hp hw_ne).mpr hpd
    exact ⟨hp, hpg, hg_ne⟩
  · rintro ⟨hp, hpg, -⟩
    have hpd : p ∣ w := by
      rw [← prime_dvd_VKSqfreeKernel hp hw_ne]
      rwa [hker]
    exact ⟨hp, hpd, hw_ne⟩

private lemma case3Wfiber_card_le {P R η : ℝ} (hη : 0 < η) (hP : 1 < P)
    (hR : R = P ^ η) {g : ℕ} (hg : g ∈ VKCase3Gset P R) :
    (case3Wfiber P R g).card ≤ 2 ^ Nat.floor (2 / η) := by
  classical
  set M : ℕ := Nat.floor (2 / η) with hM
  set S : Finset ℕ := g.primeFactors with hS
  set n : ℕ := S.card with hn
  let e : ↥S ≃ Fin n := Finset.equivFin S
  have hgC : g ∈ VKSmoothSet P R := ((mem_VKCase3Gset P R g).mp hg).1
  obtain ⟨hg1, -, -⟩ := (mem_VKSmoothSet P R g).mp hgC
  have hg_ne : g ≠ 0 := by omega
  -- For w in the fiber, get prime factorization bound
  have hmem_bound : ∀ w ∈ case3Wfiber P R g,
      (∑ q ∈ g.primeFactors, w.factorization q) ≤ M := by
    intro w hw
    have hpf := case3Wfiber_primeFactors_eq hw
    have hwC : w ∈ VKSmoothSet P R := (Finset.mem_filter.mp hw).1
    have := smooth_factorization_sum_le_floor (P := P) (R := R) (η := η) hη hP hR hwC
    rwa [hpf] at this
  -- Define the exponent-vector map on the subtype
  let phi : ↥(case3Wfiber P R g) → (Fin n → Fin (M + 1)) := fun w i =>
    ⟨w.1.factorization (e.symm i).1, by
      have hwmem : w.1 ∈ case3Wfiber P R g := w.2
      have hwC : w.1 ∈ VKSmoothSet P R := (Finset.mem_filter.mp hwmem).1
      have hker : VKSqfreeKernel w.1 = g := (Finset.mem_filter.mp hwmem).2
      obtain ⟨hw1, -, hwp⟩ := (mem_VKSmoothSet P R w.1).mp hwC
      have hw_ne : w.1 ≠ 0 := by omega
      have hpS : (e.symm i).1 ∈ g.primeFactors := (e.symm i).2
      have hp_mem := Nat.mem_primeFactors.mp hpS
      obtain ⟨hp_prime, hp_dvd_g, -⟩ := hp_mem
      have hp_dvd_w : (e.symm i).1 ∣ w.1 := by
        rw [← prime_dvd_VKSqfreeKernel hp_prime hw_ne]
        rwa [hker]
      have hpos : 0 < w.1.factorization (e.symm i).1 :=
        hp_prime.factorization_pos_of_dvd hw_ne hp_dvd_w
      have hle_sum : w.1.factorization (e.symm i).1 ≤
          ∑ q ∈ g.primeFactors, w.1.factorization q :=
        Finset.single_le_sum (f := fun q => w.1.factorization q)
          (fun q _ => Nat.zero_le _) hpS
      have hMbound : (∑ q ∈ g.primeFactors, w.1.factorization q) ≤ M :=
        hmem_bound w.1 hwmem
      exact Nat.lt_succ_of_le (le_trans hle_sum hMbound)⟩
  -- The target finset of filtered exponent vectors
  let T : Finset (Fin n → Fin (M + 1)) :=
    Finset.univ.filter (fun u : Fin n → Fin (M + 1) =>
      (∀ i, 1 ≤ (u i : ℕ)) ∧ ∑ i, (u i : ℕ) ≤ M)
  have hmemT : ∀ a ∈ (Finset.univ : Finset ↥(case3Wfiber P R g)), phi a ∈ T := by
    intro w _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro i
      have hwmem : w.1 ∈ case3Wfiber P R g := w.2
      have hwC : w.1 ∈ VKSmoothSet P R := (Finset.mem_filter.mp hwmem).1
      have hker : VKSqfreeKernel w.1 = g := (Finset.mem_filter.mp hwmem).2
      obtain ⟨hw1, -, hwp⟩ := (mem_VKSmoothSet P R w.1).mp hwC
      have hw_ne : w.1 ≠ 0 := by omega
      have hpS : (e.symm i).1 ∈ g.primeFactors := (e.symm i).2
      obtain ⟨hp_prime, hp_dvd_g, -⟩ := Nat.mem_primeFactors.mp hpS
      have hp_dvd_w : (e.symm i).1 ∣ w.1 := by
        rw [← prime_dvd_VKSqfreeKernel hp_prime hw_ne]
        rwa [hker]
      have hpos := hp_prime.factorization_pos_of_dvd hw_ne hp_dvd_w
      exact hpos
    · have hsum_eq : ∑ i : Fin n, (phi w i : ℕ) =
          ∑ i : Fin n, w.1.factorization (e.symm i).1 := rfl
      rw [hsum_eq]
      have hsum1 : ∑ i : Fin n, w.1.factorization (e.symm i).1 =
          ∑ x : ↥S, w.1.factorization x.1 := by
        exact Fintype.sum_equiv e.symm (fun i : Fin n => w.1.factorization (e.symm i).1)
          (fun x : ↥S => w.1.factorization x.1) (fun _ => rfl)
      rw [hsum1]
      rw [Finset.sum_coe_sort]
      exact hmem_bound w.1 w.2
  have hinjT : Set.InjOn phi (Finset.univ : Finset ↥(case3Wfiber P R g)) := by
    intro w1 _ w2 _ heq
    apply Subtype.ext
    have hfac : ∀ p ∈ g.primeFactors, w1.1.factorization p = w2.1.factorization p := by
      intro p hp
      have := congrFun heq (e ⟨p, hp⟩)
      -- phi w1 (e ⟨p,hp⟩) = phi w2 ...
      -- congrArg Subtype.val
      have hval := congrArg Fin.val this
      simpa [phi, e.symm_apply_apply] using hval
    have hpf1 := case3Wfiber_primeFactors_eq w1.2
    have hpf2 := case3Wfiber_primeFactors_eq w2.2
    -- recover w from exponent vectors
    calc w1.1 = ∏ p ∈ w1.1.primeFactors, p ^ (w1.1.factorization p) :=
          test_prod_factorization_nat (VKSmoothSet_ne_zero (Finset.mem_filter.mp w1.2).1)
      _ = ∏ p ∈ g.primeFactors, p ^ (w1.1.factorization p) := by rw [hpf1]
      _ = ∏ p ∈ g.primeFactors, p ^ (w2.1.factorization p) := by
          apply Finset.prod_congr rfl
          intro p hp
          rw [hfac p hp]
      _ = ∏ p ∈ w2.1.primeFactors, p ^ (w2.1.factorization p) := by rw [hpf2]
      _ = w2.1 := (test_prod_factorization_nat (VKSmoothSet_ne_zero (Finset.mem_filter.mp w2.2).1)).symm
  have hcard := Finset.card_le_card_of_injOn phi hmemT hinjT
  have hUniv : (Finset.univ : Finset ↥(case3Wfiber P R g)).card = (case3Wfiber P R g).card := by
    rw [Finset.univ_eq_attach]
    exact Finset.card_attach
  rw [hUniv] at hcard
  exact le_trans hcard (card_pos_sum_le n M)

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

private lemma succ_add_le_two_pow (a : ℕ) : a + 2 ≤ 2 ^ (a + 1) := by
  induction a with
  | zero => norm_num
  | succ a ih =>
      have hpos : 1 ≤ 2 ^ (a + 1) := Nat.succ_le_of_lt (Nat.two_pow_pos _)
      have hsucc : 2 ^ (a + 1 + 1) = 2 * 2 ^ (a + 1) := by rw [pow_succ]; ring
      omega

private lemma card_divisors_le_two_pow_omega {n : ℕ} (hn : n ≠ 0) :
    n.divisors.card ≤ 2 ^ (∑ p ∈ n.primeFactors, n.factorization p) := by
  classical
  rw [Nat.card_divisors hn]
  calc ∏ p ∈ n.primeFactors, (n.factorization p + 1)
      ≤ ∏ p ∈ n.primeFactors, 2 ^ (n.factorization p) := by
        apply Finset.prod_le_prod'
        intro p hp
        obtain ⟨hp_prime, hp_dvd, -⟩ := Nat.mem_primeFactors.mp hp
        have hpos : 0 < n.factorization p := hp_prime.factorization_pos_of_dvd hn hp_dvd
        obtain ⟨a, ha⟩ : ∃ a, n.factorization p = a + 1 :=
          ⟨n.factorization p - 1, by omega⟩
        rw [ha]
        rw [show a + 1 + 1 = a + 2 by omega]
        exact succ_add_le_two_pow a
    _ = 2 ^ (∑ p ∈ n.primeFactors, n.factorization p) := by
        rw [Finset.prod_pow_eq_pow_sum]

private lemma card_divisors_le_two_pow_floor {P R η : ℝ} (hη : 0 < η) (hP : 1 < P)
    (hR : R = P ^ η) {n : ℕ} (hn : n ∈ VKSmoothSet P R) :
    n.divisors.card ≤ 2 ^ Nat.floor (2 / η) := by
  have hn1 : 1 ≤ n := ((mem_VKSmoothSet P R n).mp hn).1
  have hn_ne : n ≠ 0 := by omega
  refine le_trans (card_divisors_le_two_pow_omega hn_ne) ?_
  exact Nat.pow_le_pow_right (by norm_num : 0 < 2)
    (smooth_factorization_sum_le_floor hη hP hR hn)

private def case3PairSet (P R : ℝ) (r : ℕ) : Finset (ℕ × ℕ) :=
  (VKSmoothSet (P ^ ((1 : ℝ) / (r : ℝ))) R ×ˢ VKSmoothSet P R).filter
    (fun dw => dw.1 * dw.2 ∈ VKSmoothSet P R)

private lemma sum_case3_num_eq_card_pairSet (P R : ℝ) (r : ℕ) :
    ∑ g ∈ VKCase3Gset P R, VKCase3Num P R r g = (case3PairSet P R r).card := by
  classical
  have hfiber : ∀ g, VKCase3DWSet P R r g =
      (case3PairSet P R r).filter (fun dw => VKSqfreeKernel dw.2 = g) := by
    intro g
    ext dw
    simp only [VKCase3DWSet, case3PairSet, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨hd, hw⟩, hker, hprod⟩
      exact ⟨⟨⟨hd, hw⟩, hprod⟩, hker⟩
    · rintro ⟨⟨⟨hd, hw⟩, hprod⟩, hker⟩
      exact ⟨⟨hd, hw⟩, hker, hprod⟩
  have hmap : ∀ x ∈ case3PairSet P R r, VKSqfreeKernel x.2 ∈ VKCase3Gset P R := by
    intro x hx
    rw [case3PairSet] at hx
    rw [Finset.mem_filter] at hx
    obtain ⟨hprod, -⟩ := hx
    rw [Finset.mem_product] at hprod
    exact case3_kernel_mem_Gset hprod.2
  have hcard := Finset.card_eq_sum_card_fiberwise
    (f := fun dw : ℕ × ℕ => VKSqfreeKernel dw.2)
    (s := case3PairSet P R r) (t := VKCase3Gset P R) hmap
  calc ∑ g ∈ VKCase3Gset P R, VKCase3Num P R r g
      = ∑ g ∈ VKCase3Gset P R,
          ((case3PairSet P R r).filter (fun dw => VKSqfreeKernel dw.2 = g)).card := by
        apply Finset.sum_congr rfl
        intro g _
        rw [VKCase3Num, hfiber g]
    _ = (case3PairSet P R r).card := hcard.symm

private lemma card_pairSet_le (P R η : ℝ) (r : ℕ) (hη : 0 < η) (hP : 1 < P)
    (hR : R = P ^ η) :
    (case3PairSet P R r).card ≤ (VKSmoothSet P R).card * 2 ^ Nat.floor (2 / η) := by
  classical
  have hmap : ∀ x ∈ case3PairSet P R r, x.1 * x.2 ∈ VKSmoothSet P R := by
    intro x hx
    exact (Finset.mem_filter.mp hx).2
  have hfib := Finset.card_eq_sum_card_fiberwise
    (f := fun dw : ℕ × ℕ => dw.1 * dw.2)
    (s := case3PairSet P R r) (t := VKSmoothSet P R) hmap
  have hfiber_le : ∀ n ∈ VKSmoothSet P R,
      ((case3PairSet P R r).filter (fun dw => dw.1 * dw.2 = n)).card ≤ n.divisors.card := by
    intro n hn
    have hmem : ∀ a ∈ (case3PairSet P R r).filter (fun dw => dw.1 * dw.2 = n),
        a.1 ∈ n.divisors := by
      intro a ha
      have ha' := Finset.mem_filter.mp ha
      have hprod : a.1 * a.2 = n := ha'.2
      have hpair := Finset.mem_filter.mp ha'.1
      have hprodmem := hpair.1
      rw [Finset.mem_product] at hprodmem
      have hn1 : 1 ≤ n := ((mem_VKSmoothSet P R n).mp hn).1
      have hn_ne : n ≠ 0 := by omega
      exact Nat.mem_divisors.mpr ⟨⟨a.2, hprod.symm⟩, hn_ne⟩
    have hinj : Set.InjOn (fun a : ℕ × ℕ => a.1)
        ↑((case3PairSet P R r).filter (fun dw => dw.1 * dw.2 = n)) := by
      intro a ha b hb hab
      have hab' : a.1 = b.1 := hab
      have ha' := Finset.mem_filter.mp ha
      have hb' := Finset.mem_filter.mp hb
      have hpa : a.1 * a.2 = n := ha'.2
      have hpb : b.1 * b.2 = n := hb'.2
      have haC : a.1 ∈ VKSmoothSet (P ^ ((1 : ℝ) / (r : ℝ))) R := by
        have hp := Finset.mem_filter.mp ha'.1
        exact (Finset.mem_product.mp hp.1).1
      have ha1pos : 0 < a.1 := by
        have := ((mem_VKSmoothSet _ R a.1).mp haC).1
        omega
      have h2 : a.2 = b.2 := by
        apply Nat.mul_left_cancel ha1pos
        calc a.1 * a.2 = n := hpa
          _ = b.1 * b.2 := hpb.symm
          _ = a.1 * b.2 := by rw [hab']
      exact Prod.ext hab' h2
    exact Finset.card_le_card_of_injOn (fun a : ℕ × ℕ => a.1) hmem hinj
  calc (case3PairSet P R r).card
      = ∑ n ∈ VKSmoothSet P R,
          ((case3PairSet P R r).filter (fun dw => dw.1 * dw.2 = n)).card := hfib
    _ ≤ ∑ n ∈ VKSmoothSet P R, n.divisors.card := Finset.sum_le_sum hfiber_le
    _ ≤ ∑ n ∈ VKSmoothSet P R, 2 ^ Nat.floor (2 / η) := by
        apply Finset.sum_le_sum
        intro n hn
        exact card_divisors_le_two_pow_floor hη hP hR hn
    _ = (VKSmoothSet P R).card * 2 ^ Nat.floor (2 / η) := by
        rw [Finset.sum_const]
        simp

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

private lemma sum_sq_le_const_mul_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfB : ∀ i ∈ s, f i ≤ B) :
    ∑ i ∈ s, f i ^ 2 ≤ B * ∑ i ∈ s, f i := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have h0 := hf0 i hi
  have hBi := hfB i hi
  nlinarith [mul_nonneg h0 (sub_nonneg.mpr hBi)]

private lemma case3_num_le_exp {P R η : ℝ} (r : ℕ) (hη : 0 < η) (hP : 1 < P)
    (hR : R = P ^ η) {g : ℕ} (hg : g ∈ VKCase3Gset P R) :
    ((VKCase3Num P R r g : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 / η) * P ^ (1 / (r : ℝ)) := by
  set N : ℕ := Nat.floor (2 / η) with hN
  have h1 := case3_num_le_card_mul_fiber P R r g
  have h2 := case3Wfiber_card_le hη hP hR hg
  have h3 : VKCase3Num P R r g ≤
      (VKSmoothSet (P ^ ((1 : ℝ) / (r : ℝ))) R).card * 2 ^ N :=
    le_trans h1 (Nat.mul_le_mul_left _ h2)
  have hcardQ := VKSmoothSet_card_le (P ^ ((1 : ℝ) / (r : ℝ))) R
  have h4 : VKCase3Num P R r g ≤ Nat.floor (P ^ ((1 : ℝ) / (r : ℝ))) * 2 ^ N :=
    le_trans h3 (Nat.mul_le_mul_right _ hcardQ)
  have h5 : ((VKCase3Num P R r g : ℕ) : ℝ) ≤
      ((Nat.floor (P ^ ((1 : ℝ) / (r : ℝ))) : ℕ) : ℝ) * ((2 ^ N : ℕ) : ℝ) := by
    exact_mod_cast h4
  have hPpos : 0 < P := by linarith
  have hXnonneg : 0 ≤ P ^ ((1 : ℝ) / (r : ℝ)) := Real.rpow_nonneg (le_of_lt hPpos) _
  have hfloor_le : ((Nat.floor (P ^ ((1 : ℝ) / (r : ℝ))) : ℕ) : ℝ) ≤ P ^ ((1 : ℝ) / (r : ℝ)) :=
    Nat.floor_le hXnonneg
  have hMle : ((N : ℕ) : ℝ) ≤ 2 / η := by
    rw [hN]
    exact Nat.floor_le (by positivity)
  have h2pow_le : ((2 ^ N : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 / η) := by
    have hcast : ((2 ^ N : ℕ) : ℝ) = (2 : ℝ) ^ N := by push_cast; ring
    rw [hcast, ← Real.rpow_natCast (2 : ℝ) N]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hMle
  have h2pow_nonneg : (0 : ℝ) ≤ ((2 ^ N : ℕ) : ℝ) := by positivity
  calc ((VKCase3Num P R r g : ℕ) : ℝ)
      ≤ ((Nat.floor (P ^ ((1 : ℝ) / (r : ℝ))) : ℕ) : ℝ) * ((2 ^ N : ℕ) : ℝ) := h5
    _ ≤ P ^ ((1 : ℝ) / (r : ℝ)) * (2 : ℝ) ^ (2 / η) := by
        exact mul_le_mul hfloor_le h2pow_le h2pow_nonneg hXnonneg
    _ = (2 : ℝ) ^ (2 / η) * P ^ (1 / (r : ℝ)) := by ring

theorem vk_case3_num_bound (k h t s r : ℕ) (η P R : ℝ)
    (hyp : VKLemma41Hyp k h t s r η P R) :
    (∑ g ∈ VKCase3Gset P R, ((VKCase3Num P R r g : ℕ) : ℝ) ^ 2) ≤
      (2 : ℝ) ^ (4 / η) * ((VKSmoothSet P R).card : ℝ) * P ^ (1 / (r : ℝ)) := by
  classical
  have hbasic := vk_case3_hyp_basic hyp
  obtain ⟨hh8, hhk, htk, hts_le, hhr, hrk, hPbig, hR_eq, hk2R, hcard_lower⟩ := hyp
  obtain ⟨ht1, hts, hs2, hr1, hP, hη, hR64, hksqrtR, hcardle⟩ := hbasic
  set N : ℕ := Nat.floor (2 / η) with hN
  -- per-g bound
  have hgbound : ∀ g ∈ VKCase3Gset P R,
      ((VKCase3Num P R r g : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 / η) * P ^ (1 / (r : ℝ)) := by
    intro g hg
    exact case3_num_le_exp r hη hP hR_eq hg
  -- sum bound
  have hsumNat : ∑ g ∈ VKCase3Gset P R, VKCase3Num P R r g ≤
      (VKSmoothSet P R).card * 2 ^ N := by
    rw [sum_case3_num_eq_card_pairSet]
    exact card_pairSet_le P R η r hη hP hR_eq
  have hMle : ((N : ℕ) : ℝ) ≤ 2 / η := by
    rw [hN]
    exact Nat.floor_le (by positivity)
  have h2pow_le : ((2 ^ N : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 / η) := by
    have hcast : ((2 ^ N : ℕ) : ℝ) = (2 : ℝ) ^ N := by push_cast; ring
    rw [hcast, ← Real.rpow_natCast (2 : ℝ) N]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hMle
  have hsumReal : ∑ g ∈ VKCase3Gset P R, ((VKCase3Num P R r g : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (2 / η) * ((VKSmoothSet P R).card : ℝ) := by
    have hcast : ((∑ g ∈ VKCase3Gset P R, VKCase3Num P R r g : ℕ) : ℝ) ≤
        (((VKSmoothSet P R).card * 2 ^ N : ℕ) : ℝ) := by
      exact_mod_cast hsumNat
    have hsum_cast : ((∑ g ∈ VKCase3Gset P R, VKCase3Num P R r g : ℕ) : ℝ) =
        ∑ g ∈ VKCase3Gset P R, ((VKCase3Num P R r g : ℕ) : ℝ) := by
      push_cast
      rfl
    have hrhs_cast : (((VKSmoothSet P R).card * 2 ^ N : ℕ) : ℝ) =
        ((VKSmoothSet P R).card : ℝ) * ((2 ^ N : ℕ) : ℝ) := by
      push_cast
      rfl
    rw [← hsum_cast]
    calc ((∑ g ∈ VKCase3Gset P R, VKCase3Num P R r g : ℕ) : ℝ)
        ≤ (((VKSmoothSet P R).card * 2 ^ N : ℕ) : ℝ) := hcast
      _ = ((VKSmoothSet P R).card : ℝ) * ((2 ^ N : ℕ) : ℝ) := hrhs_cast
      _ ≤ ((VKSmoothSet P R).card : ℝ) * (2 : ℝ) ^ (2 / η) := by
          apply mul_le_mul_of_nonneg_left h2pow_le (by positivity)
      _ = (2 : ℝ) ^ (2 / η) * ((VKSmoothSet P R).card : ℝ) := by ring
  -- final
  set B : ℝ := (2 : ℝ) ^ (2 / η) * P ^ (1 / (r : ℝ)) with hB
  have hB_nonneg : 0 ≤ B := by
    rw [hB]
    exact mul_nonneg (Real.rpow_pos_of_pos (by norm_num) _).le
      (Real.rpow_nonneg (le_of_lt (by linarith : 0 < P)) _)
  have hsq := sum_sq_le_const_mul_sum (VKCase3Gset P R)
    (fun g => ((VKCase3Num P R r g : ℕ) : ℝ)) hB_nonneg
    (fun g _ => by positivity) (fun g hg => hgbound g hg)
  calc ∑ g ∈ VKCase3Gset P R, ((VKCase3Num P R r g : ℕ) : ℝ) ^ 2
      ≤ B * ∑ g ∈ VKCase3Gset P R, ((VKCase3Num P R r g : ℕ) : ℝ) := hsq
    _ ≤ B * ((2 : ℝ) ^ (2 / η) * ((VKSmoothSet P R).card : ℝ)) := by
        exact mul_le_mul_of_nonneg_left hsumReal hB_nonneg
    _ = (2 : ℝ) ^ (4 / η) * ((VKSmoothSet P R).card : ℝ) * P ^ (1 / (r : ℝ)) := by
        rw [hB]
        have h4 : (2 : ℝ) ^ (4 / η) = (2 : ℝ) ^ (2 / η) * (2 : ℝ) ^ (2 / η) := by
          rw [show (4 : ℝ) / η = 2 / η + 2 / η by ring,
            Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        rw [h4]
        ring

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
