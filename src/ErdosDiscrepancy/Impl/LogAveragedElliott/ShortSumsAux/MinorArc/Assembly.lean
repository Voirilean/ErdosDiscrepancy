import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MinorArc.Defs
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MinorArc.ReduceToDyadic
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MinorArc.FourthMoment
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MinorArc.PrimeQuadRep
import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MinorArc.Vinogradov

/-!
# Minor arc assembly (MRT §3, (3.1))

Matomäki–Radziwiłł–Tao, arXiv:1503.05121v3, pp. 11–14: dyadic reduction, Hölder, the fourth
moment, the four-prime representation bound and Vinogradov's lemma.
-/

noncomputable section
open scoped BigOperators Classical
open MeasureTheory
open ErdosDiscrepancy.Specs.Statements

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MinorArc

private lemma ma_minInv_neg (M z : ℝ) : minInvDist M (-z) = minInvDist M z := by
  have e : ∀ w : ℝ, distToInt w = ‖(w : UnitAddCircle)‖ := by
    intro w
    rw [UnitAddCircle.norm_eq, round_eq]
    rfl
  have h : distToInt (-z) = distToInt z := by
    rw [e, e, AddCircle.coe_neg, norm_neg]
  unfold minInvDist
  rw [h]

private lemma ma_minInv_nonneg {M : ℝ} (hM : 0 ≤ M) (z : ℝ) : 0 ≤ minInvDist M z := by
  unfold minInvDist
  split_ifs
  · exact hM
  · exact le_min hM (div_nonneg zero_le_one (abs_nonneg _))

private lemma ma_sum_even (f : ℤ → ℝ) (hf : ∀ z, 0 ≤ f z) (hev : ∀ z, f (-z) = f z) (K : ℕ) :
    ∑ N ∈ Finset.Icc (-(K : ℤ)) K, f N ≤ 2 * ∑ n ∈ Finset.Icc 0 K, f n := by
  obtain ⟨A, hA⟩ : ∃ A : Finset ℤ, A = (Finset.Icc 0 K).image (fun n : ℕ => (n : ℤ)) :=
    ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Finset ℤ, B = (Finset.Icc 0 K).image (fun n : ℕ => -(n : ℤ)) :=
    ⟨_, rfl⟩
  have hsub : Finset.Icc (-(K : ℤ)) K ⊆ A ∪ B := by
    intro z hz
    rw [Finset.mem_Icc] at hz
    rw [hA, hB, Finset.mem_union, Finset.mem_image, Finset.mem_image]
    rcases le_total 0 z with h | h
    · exact Or.inl ⟨z.toNat, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
    · exact Or.inr ⟨(-z).toNat, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
  have h1 : ∑ z ∈ A, f z = ∑ n ∈ Finset.Icc 0 K, f n := by
    rw [hA, Finset.sum_image (fun a _ b _ h => by exact_mod_cast h)]
  have h2 : ∑ z ∈ B, f z = ∑ n ∈ Finset.Icc 0 K, f n := by
    rw [hB, Finset.sum_image (fun a _ b _ h => by omega)]
    exact Finset.sum_congr rfl fun n _ => hev _
  have h3 := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := f)
  have h4 : 0 ≤ ∑ z ∈ A ∩ B, f z := Finset.sum_nonneg fun z _ => hf z
  have h5 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => hf z)
  linarith

private lemma ma_geom (A : Finset ℕ) (c : ℝ) (hc : 0 < c) (hA : ∀ j ∈ A, c ≤ (2 : ℝ) ^ j) :
    ∑ j ∈ A, 1 / (2 : ℝ) ^ j ≤ 2 / c := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · rw [Finset.sum_empty]
    exact (div_pos two_pos hc).le
  have hsub : A ⊆ Finset.Ico (A.min' hne) (A.max' hne + 1) := by
    intro j hj
    rw [Finset.mem_Ico]
    exact ⟨A.min'_le j hj, Nat.lt_succ_of_le (A.le_max' j hj)⟩
  have h1 : ∑ j ∈ A, 1 / (2 : ℝ) ^ j ≤
      ∑ j ∈ Finset.Ico (A.min' hne) (A.max' hne + 1), (1 / 2 : ℝ) ^ j := by
    rw [Finset.sum_congr rfl (fun j (_ : j ∈ A) => (one_div_pow (2 : ℝ) j).symm)]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun j _ _ => pow_nonneg (by norm_num) j)
  have h2 := geom_sum_Ico_le_of_lt_one (m := A.min' hne) (n := A.max' hne + 1)
    (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have h3 : (1 / 2 : ℝ) ^ A.min' hne ≤ 1 / c := by
    rw [one_div_pow]
    exact one_div_le_one_div_of_le hc (hA _ (A.min'_mem hne))
  refine h1.trans (h2.trans ?_)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, div_le_iff₀ (by norm_num : (0 : ℝ) < 1 / 2)]
  refine h3.trans (le_of_eq ?_)
  ring

private lemma ma_holder (s : Finset ℕ) (b : ℕ → ℝ) :
    (∑ m ∈ s, b m) ^ 4 ≤ (s.card : ℝ) ^ 3 * ∑ m ∈ s, b m ^ 4 := by
  have h1 : (∑ m ∈ s, b m) ^ 2 ≤ (s.card : ℝ) * ∑ m ∈ s, b m ^ 2 := sq_sum_le_card_mul_sum_sq
  have h2 : (∑ m ∈ s, b m ^ 2) ^ 2 ≤ (s.card : ℝ) * ∑ m ∈ s, (b m ^ 2) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have h3 : ∑ m ∈ s, (b m ^ 2) ^ 2 = ∑ m ∈ s, b m ^ 4 :=
    Finset.sum_congr rfl fun m _ => by ring
  rw [h3] at h2
  calc (∑ m ∈ s, b m) ^ 4 = ((∑ m ∈ s, b m) ^ 2) ^ 2 := by ring
    _ ≤ ((s.card : ℝ) * ∑ m ∈ s, b m ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = (s.card : ℝ) ^ 2 * (∑ m ∈ s, b m ^ 2) ^ 2 := by ring
    _ ≤ (s.card : ℝ) ^ 2 * ((s.card : ℝ) * ∑ m ∈ s, b m ^ 4) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = (s.card : ℝ) ^ 3 * ∑ m ∈ s, b m ^ 4 := by ring

/-- Grouping the quadruple sum by `p₁ + p₂ - p₃ - p₄`. -/
private lemma ma_quad (P : ℝ) (Pn : ℕ) (hP : (Pn : ℝ) = P) (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime ∧ P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * P) (f : ℤ → ℝ) (hf : ∀ z, 0 ≤ f z)
    (B : ℝ) (hB : ∀ n : ℤ, ((primeQuadSet P n).card : ℝ) ≤ B) :
    ∑ p1 ∈ Q, ∑ p2 ∈ Q, ∑ p3 ∈ Q, ∑ p4 ∈ Q,
        f ((p1 : ℤ) + (p2 : ℤ) - (p3 : ℤ) - (p4 : ℤ)) ≤
      B * ∑ N ∈ Finset.Icc (-((4 * Pn : ℕ) : ℤ)) ((4 * Pn : ℕ) : ℤ), f N := by
  obtain ⟨R, hR⟩ : ∃ R : Finset ℕ, R = Finset.Icc (Nat.ceil P) ⌊2 * P⌋₊ := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : Finset ((ℕ × ℕ) × (ℕ × ℕ)),
      T = ((R ×ˢ R) ×ˢ (R ×ˢ R)).filter (fun x =>
        x.1.1.Prime ∧ x.1.2.Prime ∧ x.2.1.Prime ∧ x.2.2.Prime) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : (ℕ × ℕ) × (ℕ × ℕ) → ℤ,
      N = fun x => (x.1.1 : ℤ) + (x.1.2 : ℤ) - (x.2.1 : ℤ) - (x.2.2 : ℤ) := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := hP ▸ Nat.cast_nonneg Pn
  have hQR : ∀ p ∈ Q, p ∈ R := by
    intro p hp
    obtain ⟨_, h1, h2⟩ := hQ p hp
    rw [hR, Finset.mem_Icc, Nat.ceil_le, Nat.le_floor_iff (by linarith)]
    exact ⟨h1, h2⟩
  have h1 : ∑ p1 ∈ Q, ∑ p2 ∈ Q, ∑ p3 ∈ Q, ∑ p4 ∈ Q,
      f ((p1 : ℤ) + (p2 : ℤ) - (p3 : ℤ) - (p4 : ℤ)) =
        ∑ x ∈ (Q ×ˢ Q) ×ˢ (Q ×ˢ Q), f (N x) := by
    rw [hN, Finset.sum_product, Finset.sum_product]
    refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ => ?_
    rw [Finset.sum_product]
  have h2 : (Q ×ˢ Q) ×ˢ (Q ×ˢ Q) ⊆ T := by
    intro x hx
    simp only [Finset.mem_product] at hx
    obtain ⟨⟨ha, hb⟩, hc, hd⟩ := hx
    rw [hT, Finset.mem_filter]
    simp only [Finset.mem_product]
    exact ⟨⟨⟨hQR _ ha, hQR _ hb⟩, hQR _ hc, hQR _ hd⟩,
      (hQ _ ha).1, (hQ _ hb).1, (hQ _ hc).1, (hQ _ hd).1⟩
  have h3 : ∀ x ∈ T, N x ∈ Finset.Icc (-((4 * Pn : ℕ) : ℤ)) ((4 * Pn : ℕ) : ℤ) := by
    intro x hx
    rw [hT, Finset.mem_filter] at hx
    simp only [Finset.mem_product] at hx
    obtain ⟨⟨⟨ha, hb⟩, hc, hd⟩, _⟩ := hx
    have hle : ∀ p ∈ R, p ≤ 2 * Pn := by
      intro p hp
      rw [hR, Finset.mem_Icc] at hp
      have : ⌊2 * P⌋₊ = 2 * Pn := by
        rw [← hP, show (2 : ℝ) * (Pn : ℝ) = ((2 * Pn : ℕ) : ℝ) by push_cast; ring,
          Nat.floor_natCast]
      omega
    have := hle _ ha
    have := hle _ hb
    have := hle _ hc
    have := hle _ hd
    rw [hN, Finset.mem_Icc]
    dsimp only
    omega
  have h4 : ∀ n : ℤ, T.filter (fun x => N x = n) = primeQuadSet P n := by
    intro n
    rw [hT, Finset.filter_filter]
    unfold primeQuadSet
    rw [hN, hR]
    ext x
    simp only [Finset.mem_filter, and_assoc]
    rfl
  rw [h1]
  refine (Finset.sum_le_sum_of_subset_of_nonneg h2 (fun x _ _ => hf _)).trans ?_
  rw [← Finset.sum_fiberwise_of_maps_to h3, Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  have h5 : ∑ x ∈ T.filter (fun x => N x = n), f (N x) =
      ((primeQuadSet P n).card : ℝ) * f n := by
    rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.1 hx).2]), h4,
      Finset.sum_const, nsmul_eq_mul]
  rw [h5]
  exact mul_le_mul_of_nonneg_right (hB n) (hf n)

set_option maxHeartbeats 1000000 in
theorem minor_arc_assembly : MinorArcStatement := by
  obtain ⟨C1, hC1, hred⟩ := dyadic_reduction
  obtain ⟨C2, hC2, hfm⟩ := fourth_moment
  obtain ⟨C3, hC3, hquad⟩ := prime_quad_rep
  obtain ⟨C4, hC4, hvin⟩ := vinogradov
  obtain ⟨C5, hC5, hsumlog⟩ := dyadic_bookkeeping.1
  have hfacts := dyadic_bookkeeping.2.2
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 8 * C2 * C3 * C4 := ⟨_, rfl⟩
  have hK0 : 0 < K := hK ▸ by positivity
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = K ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := hκ ▸ Real.rpow_pos_of_pos hK0 _
  have hκ4 : κ ^ 4 = K := by
    rw [hκ, ← Real.rpow_natCast, ← Real.rpow_mul hK0.le]
    norm_num
  refine ⟨κ * C5 + 8 * C1, by positivity, ?_⟩
  intro X H W hsc g hg hg1 _ α a q happ θ hθm hθ1 hθs
  have hsc' := hsc
  obtain ⟨hX, hH, hW, hlogW, hWH, _⟩ := hsc'
  obtain ⟨hq0, hWq, hqH, hcop, hαq⟩ := happ
  have hX0 : 0 < X := by linarith
  have hH0 : 0 < H := by linarith
  have hW0 : 0 < W := by linarith
  have hq0' : (0 : ℝ) < q := by exact_mod_cast hq0
  have hL2 : 2 ≤ Real.log H := by
    refine (Real.le_log_iff_exp_le hH0).2 (le_trans ?_ hH)
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    have h1 := Real.exp_one_lt_d9
    have h2 : Real.exp 1 ^ 2 ≤ (2.7182818286 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le h1.le 2
    exact h2.trans (by norm_num)
  have hL0 : 0 < Real.log H := by linarith
  have hLL : 1 / 2 ≤ Real.log (Real.log H) := by
    have h1 := Real.log_le_log two_pos hL2
    have h2 := Real.log_two_gt_d9
    linarith
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = Real.rpow (Real.log H) (1 / 4 : ℝ) := ⟨_, rfl⟩
  obtain ⟨ω, hω⟩ : ∃ ω : ℝ, ω = Real.rpow W (1 / 4 : ℝ) := ⟨_, rfl⟩
  have hl1 : 1 ≤ l := hl ▸ Real.one_le_rpow (by linarith) (by norm_num)
  have hω0 : 0 < ω := hω ▸ Real.rpow_pos_of_pos hW0 _
  have hl4 : l ^ 4 = Real.log H := by
    rw [hl, Real.rpow_eq_pow, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    norm_num
  have hω4 : ω ^ 4 = W := by
    rw [hω, Real.rpow_eq_pow, ← Real.rpow_natCast, ← Real.rpow_mul hW0.le]
    norm_num
  have hωW : ω ≤ W ^ 200 := by
    have h1 : ω ≤ W := by
      rw [hω, Real.rpow_eq_pow]
      conv_rhs => rw [← Real.rpow_one W]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    exact h1.trans (le_self_pow₀ (by linarith) (by norm_num))
  have hT : ∀ j ∈ dyadicActiveIndex H W,
      dyadicT X H W g α θ ((2 : ℝ) ^ j) ≤
        κ * X * H * l / ω * (1 / Real.log ((2 : ℝ) ^ j)) := by
    intro j hj
    have hj' := hj
    simp only [dyadicActiveIndex, Finset.mem_filter] at hj'
    obtain ⟨_, hP1, hPQ⟩ := hj'
    unfold minorP1 at hP1
    unfold minorQ1 at hPQ
    obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (2 : ℝ) ^ j := ⟨_, rfl⟩
    have hPn : ((2 ^ j : ℕ) : ℝ) = P := by rw [hP]; push_cast; rfl
    rw [← hP] at hP1 hPQ ⊢
    have hPW : W ≤ P := by
      have h1 : W ^ 2 ≤ W ^ 200 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h2 : 2 * W ≤ W ^ 2 := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right (by linarith) hW0.le
      linarith
    have hP10 : 10 ≤ P := hW.trans hPW
    have hP0 : 0 < P := by linarith
    have hlogP : 0 < Real.log P := Real.log_pos (by linarith)
    have hPH : P ≤ H := hPQ.trans (div_le_self hH0.le (one_le_pow₀ (by linarith)))
    obtain ⟨Q, hQdef⟩ : ∃ Q : Finset ℕ, Q = dyadicBlockPrimes P (minorP1 W) (minorQ1 H W) :=
      ⟨_, rfl⟩
    have hQ : ∀ p ∈ Q, p.Prime ∧ P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * P := by
      intro p hp
      rw [hQdef, hP] at hp
      have h1 := hfacts H W hH hW hlogW hWH j hj p hp
      rw [hP]
      exact ⟨h1.1, h1.2.2.2.1, h1.2.2.2.2⟩
    have h4th := hfm X H P (by linarith) (by linarith) (by linarith) hPH g hg1 α θ hθm hθ1 hθs
      Q hQ
    -- Vinogradov
    obtain ⟨f, hf⟩ : ∃ f : ℤ → ℝ, f = fun z : ℤ => minInvDist (H / P) ((z : ℝ) * α) :=
      ⟨_, rfl⟩
    have hM0 : 0 ≤ H / P := div_nonneg hH0.le hP0.le
    have hf0 : ∀ z, 0 ≤ f z := fun z => hf ▸ ma_minInv_nonneg hM0 _
    have hfev : ∀ z, f (-z) = f z := by
      intro z
      rw [hf]
      dsimp only
      rw [Int.cast_neg, neg_mul, ma_minInv_neg]
    have hcount : ∀ n : ℤ, ((primeQuadSet P n).card : ℝ) ≤ C3 * P ^ 3 / Real.log P ^ 4 :=
      fun n => hquad P (by linarith) n
    have hq2 : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 := by
      refine hαq.trans ?_
      rw [div_le_div_iff₀ (mul_pos hq0' hH0) (pow_pos hq0' 2), one_mul]
      have h1 : (q : ℝ) * W ≤ H := (le_div_iff₀ hW0).1 hqH
      calc W * (q : ℝ) ^ 2 = (q : ℝ) * ((q : ℝ) * W) := by ring
        _ ≤ (q : ℝ) * H := mul_le_mul_of_nonneg_left h1 hq0'.le
    have hV := hvin (2 ^ j) q H α a Nat.one_le_two_pow hq0 hH0 hcop hq2
    rw [hPn] at hV
    have hlogq : Real.log q ≤ Real.log H :=
      Real.log_le_log hq0' (hqH.trans (div_le_self hH0.le (by linarith)))
    have hlogq0 : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq0)
    have hVbound : (P / (q : ℝ) + 1) * (H / P + (q : ℝ) * Real.log q) ≤
        4 * (H * Real.log H / W) := by
      have e1 : P / (q : ℝ) * (H / P) = H / q := by field_simp; ring
      have e2 : P / (q : ℝ) * ((q : ℝ) * Real.log q) = P * Real.log q := by field_simp; ring
      have e3 : (P / (q : ℝ) + 1) * (H / P + (q : ℝ) * Real.log q) =
          P / (q : ℝ) * (H / P) + P / (q : ℝ) * ((q : ℝ) * Real.log q) + H / P +
            (q : ℝ) * Real.log q := by ring
      rw [e3, e1, e2]
      have hHW : H / W ≤ H * Real.log H / W :=
        div_le_div_of_nonneg_right (le_mul_of_one_le_right hH0.le (by linarith)) hW0.le
      have t1 : H / q ≤ H * Real.log H / W :=
        (div_le_div_of_nonneg_left hH0.le hW0 hWq.le).trans hHW
      have t2 : P * Real.log q ≤ H * Real.log H / W := by
        have h1 : P ≤ H / W := by
          refine hPQ.trans (div_le_div_of_nonneg_left hH0.le hW0 ?_)
          exact le_self_pow₀ (by linarith) (by norm_num)
        refine (mul_le_mul h1 hlogq hlogq0 (div_nonneg hH0.le hW0.le)).trans (le_of_eq ?_)
        ring
      have t3 : H / P ≤ H * Real.log H / W :=
        (div_le_div_of_nonneg_left hH0.le hW0 hPW).trans hHW
      have t4 : (q : ℝ) * Real.log q ≤ H * Real.log H / W := by
        refine (mul_le_mul hqH hlogq hlogq0 (div_nonneg hH0.le hW0.le)).trans (le_of_eq ?_)
        ring
      linarith only [t1, t2, t3, t4]
    have hsumf : ∑ N ∈ Finset.Icc (-((4 * 2 ^ j : ℕ) : ℤ)) ((4 * 2 ^ j : ℕ) : ℤ), f N ≤
        8 * C4 * (H * Real.log H / W) := by
      refine (ma_sum_even f hf0 hfev _).trans ?_
      have h1 : ∑ n ∈ Finset.Icc 0 (4 * 2 ^ j), f ((n : ℕ) : ℤ) ≤
          C4 * (4 * (H * Real.log H / W)) := by
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun n _ => ?_))
          (hV.trans (mul_le_mul_of_nonneg_left hVbound hC4.le))
        rw [hf]
        dsimp only
        rw [Int.cast_natCast]
      linarith only [h1]
    have hfour : ∑ m ∈ Finset.Icc 1 ⌊X / P⌋₊, ‖blockB X H g α θ Q m‖ ^ 4 ≤
        K * X * H ^ 4 * P ^ 3 * Real.log H / (W * Real.log P ^ 4) := by
      refine h4th.trans ?_
      have h1 := ma_quad P (2 ^ j) hPn Q hQ f hf0 _ hcount
      rw [hf] at h1
      dsimp only at h1
      rw [← hf] at h1
      have hB0 : 0 ≤ C3 * P ^ 3 / Real.log P ^ 4 :=
        div_nonneg (mul_nonneg hC3.le (pow_nonneg hP0.le _)) (pow_nonneg hlogP.le _)
      have h2 := h1.trans (mul_le_mul_of_nonneg_left hsumf hB0)
      refine (mul_le_mul_of_nonneg_left h2 (show 0 ≤ C2 * (X * H ^ 3) from
        mul_nonneg hC2.le (mul_nonneg hX0.le (pow_nonneg hH0.le _)))).trans (le_of_eq ?_)
      rw [hK]
      field_simp
      ring
    have hTP : dyadicT X H W g α θ P ^ 4 ≤ (κ * X * H * l / ω * (1 / Real.log P)) ^ 4 := by
      unfold dyadicT
      rw [← hQdef]
      refine (ma_holder _ _).trans ?_
      have hcard : ((Finset.Icc 1 ⌊X / P⌋₊).card : ℝ) ≤ X / P := by
        rw [Nat.card_Icc, Nat.add_sub_cancel]
        exact Nat.floor_le (div_nonneg hX0.le hP0.le)
      have h1 := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 3) hfour
        (Finset.sum_nonneg fun m _ => pow_nonneg (norm_nonneg _) 4)
        (pow_nonneg (div_nonneg hX0.le hP0.le) 3)
      refine h1.trans (le_of_eq ?_)
      have e : (κ * X * H * l / ω * (1 / Real.log P)) ^ 4 =
          κ ^ 4 * X ^ 4 * H ^ 4 * l ^ 4 / ω ^ 4 * (1 / Real.log P ^ 4) := by
        rw [mul_pow, div_pow, mul_pow, mul_pow, mul_pow, one_div_pow]
      rw [e, hκ4, hl4, hω4]
      field_simp
      ring
    have hR0 : 0 ≤ κ * X * H * l / ω * (1 / Real.log P) := by
      have : 0 ≤ l := by linarith
      positivity
    have hT0 : 0 ≤ dyadicT X H W g α θ P :=
      Finset.sum_nonneg fun m _ => norm_nonneg _
    exact (pow_le_pow_iff_left₀ hT0 hR0 (by norm_num)).1 hTP
  refine (hred X H W hsc g hg hg1 α θ hθm hθ1 hθs).trans ?_
  rw [Finset.sum_add_distrib, ← hl, ← hω]
  have hA0 : 0 ≤ κ * X * H * l / ω := by
    have : 0 ≤ l := by linarith
    positivity
  have hmain : ∑ j ∈ dyadicActiveIndex H W, dyadicT X H W g α θ ((2 : ℝ) ^ j) ≤
      κ * X * H * l / ω * (C5 * Real.log (Real.log H)) := by
    refine (Finset.sum_le_sum hT).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hsumlog H W hH hW hlogW hWH) hA0
  have herr : ∑ j ∈ dyadicActiveIndex H W, C1 * (H * X / (2 : ℝ) ^ j) ≤
      C1 * (H * X) * (4 / W ^ 200) := by
    have h1 : ∀ j ∈ dyadicActiveIndex H W, C1 * (H * X / (2 : ℝ) ^ j) =
        C1 * (H * X) * (1 / (2 : ℝ) ^ j) := fun j _ => by ring
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC1.le (mul_nonneg hH0.le hX0.le))
    have h2 := ma_geom (dyadicActiveIndex H W) (W ^ 200 / 2)
      (div_pos (pow_pos hW0 _) two_pos) (fun j hj => by
        simp only [dyadicActiveIndex, Finset.mem_filter] at hj
        have h3 := hj.2.1
        unfold minorP1 at h3
        linarith)
    refine h2.trans (le_of_eq ?_)
    rw [div_div_eq_mul_div]
    norm_num
  refine (add_le_add hmain herr).trans ?_
  obtain ⟨F, hF⟩ : ∃ F : ℝ, F = l * Real.log (Real.log H) / ω := ⟨_, rfl⟩
  rw [← hF]
  have hF2 : 1 / 2 / W ^ 200 ≤ F := by
    rw [hF]
    have h1 : 1 / 2 ≤ l * Real.log (Real.log H) := by
      have := mul_le_mul hl1 hLL (by norm_num) (by linarith)
      linarith
    exact div_le_div₀ (le_trans (by norm_num) h1) h1 hω0 hωW
  have e1 : κ * X * H * l / ω * (C5 * Real.log (Real.log H)) = κ * C5 * F * (H * X) := by
    rw [hF]; ring
  have h2 : C1 * (H * X) * (4 / W ^ 200) ≤ 8 * C1 * F * (H * X) := by
    have h3 : 4 / W ^ 200 = 8 * (1 / 2 / W ^ 200) := by ring
    rw [h3]
    have h4 := mul_le_mul_of_nonneg_left hF2
      (show 0 ≤ 8 * C1 * (H * X) from
        mul_nonneg (by linarith) (mul_nonneg hH0.le hX0.le))
    linarith only [h4]
  rw [e1]
  refine (add_le_add le_rfl h2).trans (le_of_eq ?_)
  ring

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.MinorArc
