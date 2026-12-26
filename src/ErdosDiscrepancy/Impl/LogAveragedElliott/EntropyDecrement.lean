import ErdosDiscrepancy.Specs.LogAveragedElliott
import ErdosDiscrepancy.Impl.LogAveragedElliott.AffineInvariance

/-!
# Entropy decrement (`arXiv:1509.05422`, Lemma 3.2) and weak uniform distribution (Lemma 3.3)

The Shannon inequalities (3.1)–(3.7) are derived from Gibbs' inequality for the entropy of
`Specs.entropyOf`.  Translation invariance of the logarithmic weights gives the relative
subadditivity of (3.11)–(3.12).  Since only the `o`-form (3.13) is needed, the iteration uses
the block count `⌈K log H⌉`, and divergence is obtained from `log log log H_J → ∞`.
-/

namespace ErdosDiscrepancy.Impl.LogAveragedElliott

open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Specs.LogAveragedElliott
open scoped BigOperators Classical

noncomputable section

namespace EntropyAux

section Shannon

variable {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
variable {s : Finset ℕ} {w : ℕ → ℝ}

lemma probOf_nonneg (hw : ∀ n ∈ s, 0 < w n) (f : ℕ → α) (a : α) : 0 ≤ probOf s w f a := by
  unfold probOf
  exact div_nonneg (Finset.sum_nonneg fun n hn => (hw n (Finset.mem_filter.1 hn).1).le)
    (Finset.sum_nonneg fun n hn => (hw n hn).le)

lemma probOf_pos (hw : ∀ n ∈ s, 0 < w n) (f : ℕ → α) {n : ℕ} (hn : n ∈ s) :
    0 < probOf s w f (f n) := by
  unfold probOf
  refine div_pos (Finset.sum_pos (fun m hm => hw m (Finset.mem_filter.1 hm).1)
    ⟨n, Finset.mem_filter.2 ⟨hn, rfl⟩⟩) (Finset.sum_pos hw ⟨n, hn⟩)

lemma probOf_le_one (hw : ∀ n ∈ s, 0 < w n) (f : ℕ → α) (a : α) : probOf s w f a ≤ 1 := by
  unfold probOf
  refine div_le_one_of_le₀ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun n hn _ => (hw n hn).le) (Finset.sum_nonneg fun n hn => (hw n hn).le)

lemma probOf_eq_zero (f : ℕ → α) {a : α} (ha : a ∉ s.image f) : probOf s w f a = 0 := by
  unfold probOf
  rw [Finset.filter_eq_empty_iff.2, Finset.sum_empty, zero_div]
  intro n hn h
  exact ha (Finset.mem_image.2 ⟨n, hn, h⟩)

lemma expect_comp (f : ℕ → α) (g : α → ℝ) :
    ∑ n ∈ s, w n / (∑ m ∈ s, w m) * g (f n) = ∑ a ∈ s.image f, probOf s w f a * g a := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := s.image f)
    (fun n hn => Finset.mem_image_of_mem f hn)]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold probOf
  rw [Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [(Finset.mem_filter.1 hn).2]

lemma sum_mu (hw : ∀ n ∈ s, 0 < w n) (hs : s.Nonempty) :
    ∑ n ∈ s, w n / (∑ m ∈ s, w m) = 1 := by
  rw [← Finset.sum_div, div_self (Finset.sum_pos hw hs).ne']

lemma sum_probOf (hw : ∀ n ∈ s, 0 < w n) (hs : s.Nonempty) (f : ℕ → α) :
    ∑ a ∈ s.image f, probOf s w f a = 1 := by
  have h := expect_comp (s := s) (w := w) f (fun _ => (1 : ℝ))
  simp only [mul_one] at h
  rw [← h, sum_mu hw hs]

lemma shannonTerm_eq {p : ℝ} (hp : 0 ≤ p) : shannonTerm p = p * (-Real.log p) := by
  unfold shannonTerm
  split_ifs with h
  · ring
  · have : p = 0 := le_antisymm (not_lt.1 h) hp
    simp [this]

lemma entropy_eq (hw : ∀ n ∈ s, 0 < w n) (f : ℕ → α) :
    entropyOf s w f = ∑ n ∈ s, w n / (∑ m ∈ s, w m) * (-Real.log (probOf s w f (f n))) := by
  rw [expect_comp f (fun a => -Real.log (probOf s w f a))]
  change ∑ a ∈ s.image f, shannonTerm (probOf s w f a) = _
  exact Finset.sum_congr rfl fun a _ => shannonTerm_eq (probOf_nonneg hw f a)

lemma entropy_eq_sum_superset (f : ℕ → α) (T : Finset α) (hT : ∀ n ∈ s, f n ∈ T) :
    entropyOf s w f = ∑ a ∈ T, shannonTerm (probOf s w f a) := by
  change ∑ a ∈ s.image f, shannonTerm (probOf s w f a) = _
  refine Finset.sum_subset ?_ ?_
  · intro a ha
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 ha
    exact hT n hn
  · intro a _ ha
    rw [probOf_eq_zero f ha]
    simp [shannonTerm]

lemma entropy_nonneg (hw : ∀ n ∈ s, 0 < w n) (f : ℕ → α) : 0 ≤ entropyOf s w f := by
  rw [entropy_eq hw]
  refine Finset.sum_nonneg fun n hn => mul_nonneg
    (div_nonneg (hw n hn).le (Finset.sum_nonneg fun m hm => (hw m hm).le)) ?_
  have := Real.log_nonpos (probOf_nonneg hw f (f n)) (probOf_le_one hw f (f n))
  linarith

/-- If `g` is a function of `f` on `s`, then `H(g) ≤ H(f)`. -/
lemma entropy_mono (hw : ∀ n ∈ s, 0 < w n) (f : ℕ → α) (g : ℕ → β)
    (h : ∀ n m : ℕ, f n = f m → g n = g m) : entropyOf s w g ≤ entropyOf s w f := by
  rw [entropy_eq hw, entropy_eq hw]
  have hW : 0 ≤ ∑ m ∈ s, w m := Finset.sum_nonneg fun m hm => (hw m hm).le
  refine Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (neg_le_neg ?_)
    (div_nonneg (hw n hn).le hW)
  refine Real.log_le_log (probOf_pos hw f hn) ?_
  unfold probOf
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) hW
  · intro m hm
    rw [Finset.mem_filter] at hm ⊢
    exact ⟨hm.1, h m n hm.2⟩
  · intro m hm _
    exact (hw m (Finset.mem_filter.1 hm).1).le

/-- Gibbs' inequality. -/
lemma gibbs (hw : ∀ n ∈ s, 0 < w n) (hs : s.Nonempty) (f : ℕ → α) (q : ℕ → ℝ)
    (hq : ∀ n ∈ s, 0 < q n)
    (h : ∑ n ∈ s, w n / (∑ m ∈ s, w m) * (q n / probOf s w f (f n)) ≤ 1) :
    entropyOf s w f ≤ ∑ n ∈ s, w n / (∑ m ∈ s, w m) * (-Real.log (q n)) := by
  rw [entropy_eq hw]
  have hW : 0 < ∑ m ∈ s, w m := Finset.sum_pos hw hs
  have h1 := sum_mu hw hs
  have key : ∀ n ∈ s, w n / (∑ m ∈ s, w m) * (-Real.log (probOf s w f (f n))) ≤
      w n / (∑ m ∈ s, w m) * (-Real.log (q n)) +
        w n / (∑ m ∈ s, w m) * (q n / probOf s w f (f n)) - w n / (∑ m ∈ s, w m) := by
    intro n hn
    have hp := probOf_pos hw f hn
    have h2 := Real.log_le_sub_one_of_pos (div_pos (hq n hn) hp)
    rw [Real.log_div (hq n hn).ne' hp.ne'] at h2
    have hμ : 0 ≤ w n / (∑ m ∈ s, w m) := div_nonneg (hw n hn).le hW.le
    have h3 := mul_le_mul_of_nonneg_left h2 hμ
    rw [mul_sub, mul_sub, mul_one] at h3
    rw [mul_neg, mul_neg]
    linarith
  have h4 := Finset.sum_le_sum key
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, h1] at h4
  linarith

lemma entropy_le_log_card (hw : ∀ n ∈ s, 0 < w n) (hs : s.Nonempty) (f : ℕ → α)
    (T : Finset α) (hT : ∀ n ∈ s, f n ∈ T) : entropyOf s w f ≤ Real.log T.card := by
  have hTne : T.Nonempty := let ⟨n, hn⟩ := hs; ⟨f n, hT n hn⟩
  have hc : (0 : ℝ) < T.card := by exact_mod_cast hTne.card_pos
  refine (gibbs hw hs f (fun _ => ((T.card : ℝ))⁻¹) (fun _ _ => inv_pos.2 hc) ?_).trans_eq ?_
  · refine (expect_comp f (fun a => (T.card : ℝ)⁻¹ / probOf s w f a)).le.trans ?_
    calc ∑ a ∈ s.image f, probOf s w f a * ((T.card : ℝ)⁻¹ / probOf s w f a)
        ≤ ∑ _a ∈ s.image f, (T.card : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun a ha => ?_
          obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 ha
          rw [mul_div_cancel₀ _ (probOf_pos hw f hn).ne']
      _ ≤ ∑ _a ∈ T, (T.card : ℝ)⁻¹ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => (inv_pos.2 hc).le
          intro a ha
          obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 ha
          exact hT n hn
      _ = 1 := by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc.ne']
  · rw [← Finset.sum_mul, sum_mu hw hs, one_mul, Real.log_inv, neg_neg]

lemma sum_probOf_pair (f : ℕ → α) (y : ℕ → γ) (c : γ) :
    ∑ a ∈ s.image f, probOf s w (fun n => (f n, y n)) (a, c) = probOf s w y c := by
  unfold probOf
  rw [← Finset.sum_div]
  congr 1
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := s.image f)
    (s := s.filter (fun n => y n = c))
    (fun n hn => Finset.mem_image_of_mem f (Finset.mem_filter.1 hn).1)]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr ?_ fun _ _ => rfl
  ext n
  simp only [Finset.mem_filter, Prod.mk.injEq]
  tauto

/-- Strong subadditivity `H(f,g,y) + H(y) ≤ H(f,y) + H(g,y)`. -/
lemma strong_sub (hw : ∀ n ∈ s, 0 < w n) (hs : s.Nonempty) (f : ℕ → α) (g : ℕ → β)
    (y : ℕ → γ) :
    entropyOf s w (fun n => (f n, g n, y n)) + entropyOf s w y ≤
      entropyOf s w (fun n => (f n, y n)) + entropyOf s w (fun n => (g n, y n)) := by
  obtain ⟨F, hF⟩ : ∃ F : ℕ → α × β × γ, F = fun n => (f n, g n, y n) := ⟨_, rfl⟩
  obtain ⟨pf, hpf⟩ : ∃ pf : α × γ → ℝ, pf = probOf s w (fun n => (f n, y n)) := ⟨_, rfl⟩
  obtain ⟨pg, hpg⟩ : ∃ pg : β × γ → ℝ, pg = probOf s w (fun n => (g n, y n)) := ⟨_, rfl⟩
  obtain ⟨py, hpy⟩ : ∃ py : γ → ℝ, py = probOf s w y := ⟨_, rfl⟩
  rw [← hF]
  have pfpos : ∀ n ∈ s, 0 < pf (f n, y n) := fun n hn => by
    rw [hpf]; exact probOf_pos hw (fun n => (f n, y n)) hn
  have pgpos : ∀ n ∈ s, 0 < pg (g n, y n) := fun n hn => by
    rw [hpg]; exact probOf_pos hw (fun n => (g n, y n)) hn
  have pypos : ∀ n ∈ s, 0 < py (y n) := fun n hn => by rw [hpy]; exact probOf_pos hw y hn
  have h := gibbs hw hs F (fun n => pf (f n, y n) * pg (g n, y n) / py (y n))
    (fun n hn => div_pos (mul_pos (pfpos n hn) (pgpos n hn)) (pypos n hn)) ?_
  · have e : ∑ n ∈ s, w n / (∑ m ∈ s, w m) *
          (-Real.log (pf (f n, y n) * pg (g n, y n) / py (y n))) =
        entropyOf s w (fun n => (f n, y n)) + entropyOf s w (fun n => (g n, y n)) -
          entropyOf s w y := by
      rw [entropy_eq hw y, entropy_eq hw (fun n => (f n, y n)),
        entropy_eq hw (fun n => (g n, y n)), ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [Real.log_div (mul_pos (pfpos n hn) (pgpos n hn)).ne' (pypos n hn).ne',
        Real.log_mul (pfpos n hn).ne' (pgpos n hn).ne', hpf, hpg, hpy]
      ring
    rw [e] at h
    linarith
  · have e := expect_comp (s := s) (w := w) F
      (fun t => pf (t.1, t.2.2) * pg (t.2.1, t.2.2) / py t.2.2 / probOf s w F t)
    have e' : ∑ n ∈ s, w n / (∑ m ∈ s, w m) *
          (pf (f n, y n) * pg (g n, y n) / py (y n) / probOf s w F (F n)) =
        ∑ n ∈ s, w n / (∑ m ∈ s, w m) *
          (fun t : α × β × γ => pf (t.1, t.2.2) * pg (t.2.1, t.2.2) / py t.2.2 / probOf s w F t)
            (F n) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [hF]
    rw [e', e]
    have pnn : ∀ c, 0 ≤ py c := fun c => by rw [hpy]; exact probOf_nonneg hw y c
    have hnn : ∀ t : α × β × γ, 0 ≤ pf (t.1, t.2.2) * pg (t.2.1, t.2.2) / py t.2.2 := by
      intro t
      refine div_nonneg (mul_nonneg ?_ ?_) (pnn _)
      · rw [hpf]; exact probOf_nonneg hw _ _
      · rw [hpg]; exact probOf_nonneg hw _ _
    calc ∑ t ∈ s.image F, probOf s w F t *
          (pf (t.1, t.2.2) * pg (t.2.1, t.2.2) / py t.2.2 / probOf s w F t)
        = ∑ t ∈ s.image F, pf (t.1, t.2.2) * pg (t.2.1, t.2.2) / py t.2.2 := by
          refine Finset.sum_congr rfl fun t ht => ?_
          obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 ht
          rw [mul_div_cancel₀ _ (probOf_pos hw F hn).ne']
      _ ≤ ∑ t ∈ (s.image f) ×ˢ ((s.image g) ×ˢ (s.image y)),
            pf (t.1, t.2.2) * pg (t.2.1, t.2.2) / py t.2.2 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun t _ _ => hnn t
          intro t ht
          obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 ht
          simp only [hF, Finset.mem_product]
          exact ⟨Finset.mem_image_of_mem f hn, Finset.mem_image_of_mem g hn,
            Finset.mem_image_of_mem y hn⟩
      _ = ∑ c ∈ s.image y, ∑ a ∈ s.image f, ∑ b ∈ s.image g,
            pf (a, c) * pg (b, c) / py c := by
          rw [Finset.sum_product]
          simp only [Finset.sum_product]
          rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm]
          rw [Finset.sum_comm]
      _ = ∑ c ∈ s.image y, py c := by
          refine Finset.sum_congr rfl fun c hc => ?_
          have h1 : ∑ a ∈ s.image f, pf (a, c) = py c := by
            rw [hpf, hpy]; exact sum_probOf_pair f y c
          have h2 : ∑ b ∈ s.image g, pg (b, c) = py c := by
            rw [hpg, hpy]; exact sum_probOf_pair g y c
          have hc0 : 0 < py c := by
            obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hc
            exact pypos n hn
          calc ∑ a ∈ s.image f, ∑ b ∈ s.image g, pf (a, c) * pg (b, c) / py c
              = (∑ a ∈ s.image f, pf (a, c)) * (∑ b ∈ s.image g, pg (b, c)) / py c := by
                rw [Finset.sum_mul_sum, Finset.sum_div]
                exact Finset.sum_congr rfl fun a _ => (Finset.sum_div _ _ _).symm
            _ = py c := by rw [h1, h2, mul_div_assoc, div_self hc0.ne', mul_one]
      _ = 1 := by rw [hpy]; exact sum_probOf hw hs y

/-- Iterated subadditivity of conditional entropy. -/
lemma entropy_list_le (hw : ∀ n ∈ s, 0 < w n) (hs : s.Nonempty) (f : ℕ → ℕ → α) (y : ℕ → γ)
    (k : ℕ) :
    entropyOf s w (fun n => ((List.range k).map (fun i => f i n), y n)) ≤
      entropyOf s w y +
        ∑ i ∈ Finset.range k, (entropyOf s w (fun n => (f i n, y n)) - entropyOf s w y) := by
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, add_zero]
    refine entropy_mono hw y _ fun n m h => ?_
    simp [h]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h1 : entropyOf s w (fun n => ((List.range (k + 1)).map (fun i => f i n), y n)) ≤
        entropyOf s w (fun n => ((List.range k).map (fun i => f i n), f k n, y n)) := by
      refine entropy_mono hw _ _ fun n m h => ?_
      simp only [Prod.mk.injEq] at h ⊢
      refine ⟨?_, h.2.2⟩
      rw [List.range_succ, List.map_append, List.map_append, h.1]
      simp [h.2.1]
    have h2 := strong_sub hw hs (fun n => (List.range k).map (fun i => f i n)) (f k) y
    linarith

end Shannon

/-! ### Translation invariance of logarithmic weights -/

lemma shift_one (L R : ℕ) (f : ℕ → ℝ) (h0 : ∀ n, 0 ≤ f n) (h1 : ∀ n, f n ≤ 1) :
    |∑ n ∈ Finset.Ioc L R, f (n + 1) / (n : ℝ) - ∑ n ∈ Finset.Ioc L R, f n / (n : ℝ)| ≤ 1 := by
  rcases le_or_lt R L with hRL | hRL
  · rw [Finset.Ioc_eq_empty (by omega)]; simp
  have key : ∀ R, L + 1 ≤ R → ∃ T : ℝ, 0 ≤ T ∧ T ≤ 1 / ((L : ℝ) + 1) - 1 / (R : ℝ) ∧
      ∑ n ∈ Finset.Ioc L R, f (n + 1) / (n : ℝ) - ∑ n ∈ Finset.Ioc L R, f n / (n : ℝ)
        = f (R + 1) / (R : ℝ) - f (L + 1) / ((L : ℝ) + 1) + T := by
    intro R hR
    induction R, hR using Nat.le_induction with
    | base =>
      refine ⟨0, le_rfl, by push_cast; linarith, ?_⟩
      rw [Nat.Ioc_succ_singleton, Finset.sum_singleton, Finset.sum_singleton]
      push_cast; ring
    | succ R hR ih =>
      obtain ⟨T, hT0, hT1, hT⟩ := ih
      have hR0 : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
      have hmono : (1 : ℝ) / ((R : ℝ) + 1) ≤ 1 / (R : ℝ) :=
        one_div_le_one_div_of_le hR0 (by linarith)
      refine ⟨T + f (R + 1) * (1 / (R : ℝ) - 1 / ((R : ℝ) + 1)), ?_, ?_, ?_⟩
      · have := mul_nonneg (h0 (R + 1)) (sub_nonneg.2 hmono); linarith
      · have := mul_le_mul_of_nonneg_right (h1 (R + 1)) (sub_nonneg.2 hmono)
        push_cast; linarith
      · rw [Finset.sum_Ioc_succ_top (by omega), Finset.sum_Ioc_succ_top (by omega),
          add_sub_add_comm, hT]
        push_cast; ring
  obtain ⟨T, hT0, hT1, hT⟩ := key R hRL
  rw [hT, abs_le]
  have hR0 : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hL1 : (1 : ℝ) / ((L : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    linarith
  have a1 : 0 ≤ f (R + 1) / (R : ℝ) := div_nonneg (h0 _) hR0.le
  have a2 : f (R + 1) / (R : ℝ) ≤ 1 / (R : ℝ) := div_le_div_of_nonneg_right (h1 _) hR0.le
  have a3 : 0 ≤ f (L + 1) / ((L : ℝ) + 1) := div_nonneg (h0 _) (by positivity)
  have a4 : f (L + 1) / ((L : ℝ) + 1) ≤ 1 / ((L : ℝ) + 1) :=
    div_le_div_of_nonneg_right (h1 _) (by positivity)
  have a5 : 0 ≤ 1 / (R : ℝ) := by positivity
  constructor <;> linarith

lemma shift_many (L R m : ℕ) (f : ℕ → ℝ) (h0 : ∀ n, 0 ≤ f n) (h1 : ∀ n, f n ≤ 1) :
    |∑ n ∈ Finset.Ioc L R, f (n + m) / (n : ℝ) - ∑ n ∈ Finset.Ioc L R, f n / (n : ℝ)| ≤ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := shift_one L R (fun n => f (n + m)) (fun n => h0 _) (fun n => h1 _)
    have e : ∀ n : ℕ, f (n + 1 + m) = f (n + (m + 1)) := fun n => by
      rw [Nat.add_assoc, Nat.add_comm 1 m]
    simp only [e] at h
    push_cast
    refine (abs_sub_le _ (∑ n ∈ Finset.Ioc L R, f (n + m) / (n : ℝ)) _).trans ?_
    linarith

lemma probOf_shift {α : Type*} [DecidableEq α] (x ω : ℝ) (F : ℕ → α) (m : ℕ) (a : α)
    (hW : 0 < harmonicMass x ω) :
    |probOf (logSupport x ω) logWeight (fun n => F (n + m)) a -
        probOf (logSupport x ω) logWeight F a| ≤ m / harmonicMass x ω := by
  have e : ∀ G : ℕ → α, probOf (logSupport x ω) logWeight G a =
      (∑ n ∈ Finset.Ioc ⌊x / ω⌋₊ ⌊x⌋₊, (if G n = a then (1 : ℝ) else 0) / (n : ℝ)) /
        harmonicMass x ω := by
    intro G
    unfold probOf logSupport harmonicMass logWeight
    rw [Finset.sum_filter]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> simp
  rw [e, e, ← sub_div, abs_div, abs_of_pos hW]
  refine div_le_div_of_nonneg_right ?_ hW.le
  exact shift_many _ _ m (fun n => if F n = a then (1 : ℝ) else 0)
    (fun n => by dsimp only; split_ifs <;> norm_num)
    (fun n => by dsimp only; split_ifs <;> norm_num)

lemma shannon_unif (η : ℝ) (hη : 0 < η) : ∃ τ : ℝ, 0 < τ ∧ ∀ p q : ℝ, 0 ≤ p → p ≤ 1 →
    0 ≤ q → q ≤ 1 → |p - q| ≤ τ → shannonTerm p ≤ shannonTerm q + η := by
  have h := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).uniformContinuousOn_of_continuous
    Real.continuous_negMulLog.continuousOn
  rw [Metric.uniformContinuousOn_iff_le] at h
  obtain ⟨τ, hτ, H⟩ := h η hη
  refine ⟨τ, hτ, fun p q p0 p1 q0 q1 hpq => ?_⟩
  have h' := H p ⟨p0, p1⟩ q ⟨q0, q1⟩ (by rwa [Real.dist_eq])
  rw [Real.dist_eq] at h'
  have e : ∀ t : ℝ, 0 ≤ t → shannonTerm t = Real.negMulLog t := fun t ht => by
    rw [shannonTerm_eq ht, Real.negMulLog]; ring
  rw [e p p0, e q q0]
  linarith [(abs_le.1 h').2]

lemma logWeight_pos (x ω : ℝ) : ∀ n ∈ logSupport x ω, 0 < logWeight n := by
  intro n hn
  unfold logSupport at hn
  have h1 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.1 hn).1
  have : (0 : ℝ) < n := by exact_mod_cast h1
  unfold logWeight
  positivity

lemma logSupport_nonempty (x ω : ℝ) (hW : 0 < harmonicMass x ω) : (logSupport x ω).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro h
  unfold logSupport at h
  unfold harmonicMass at hW
  rw [h, Finset.sum_empty] at hW
  exact lt_irrefl _ hW

lemma mass_ge (x ω B : ℝ) (hB : 0 ≤ B) (hω : 2 * Real.exp B ≤ ω) (hωx : ω ≤ x) :
    B ≤ harmonicMass x ω := by
  have h1 : (1 : ℝ) ≤ Real.exp B := Real.one_le_exp hB
  have h2 := AffineInvariance.log_le_mass (x := x) (ω := ω) (by linarith) hωx
  have h3 := Real.log_le_log (by positivity) hω
  rw [Real.log_mul (by norm_num) (Real.exp_pos B).ne', Real.log_exp] at h3
  linarith

/-! ### Finite alphabets -/

def Vset (ε : ℝ) : Finset ℂ :=
  ((Finset.Icc (-(⌈1 / ε ^ 2⌉ + 1)) (⌈1 / ε ^ 2⌉ + 1)) ×ˢ
    (Finset.Icc (-(⌈1 / ε ^ 2⌉ + 1)) (⌈1 / ε ^ 2⌉ + 1))).image
    fun t : ℤ × ℤ => ((t.1 : ℂ) * (ε ^ 2 : ℂ)) + (((t.2 : ℂ) * (ε ^ 2 : ℂ)) * Complex.I)

lemma roundLattice_mem (ε : ℝ) (hε : 0 < ε) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    roundLattice ε z ∈ Vset ε := by
  have key : ∀ t : ℝ, |t| ≤ 1 → ⌊t / ε ^ 2 + 1 / 2⌋ ∈
      Finset.Icc (-(⌈1 / ε ^ 2⌉ + 1)) (⌈1 / ε ^ 2⌉ + 1) := by
    intro t ht
    have hε2 : (0 : ℝ) < ε ^ 2 := by positivity
    have h1 : |t / ε ^ 2| ≤ (⌈1 / ε ^ 2⌉ : ℝ) := by
      rw [abs_div, abs_of_pos hε2]
      exact (div_le_div_of_nonneg_right ht hε2.le).trans (Int.le_ceil _)
    obtain ⟨h2, h3⟩ := abs_le.1 h1
    rw [Finset.mem_Icc]
    constructor
    · rw [Int.le_floor]; push_cast; linarith
    · have : ⌊t / ε ^ 2 + 1 / 2⌋ < ⌈1 / ε ^ 2⌉ + 1 := by
        rw [Int.floor_lt]; push_cast; linarith
      omega
  have hre : |z.re| ≤ 1 := (Complex.abs_re_le_abs z).trans hz
  have him : |z.im| ≤ 1 := (Complex.abs_im_le_abs z).trans hz
  unfold Vset roundLattice
  exact Finset.mem_image.2 ⟨(⌊z.re / ε ^ 2 + 1 / 2⌋, ⌊z.im / ε ^ 2 + 1 / 2⌋),
    Finset.mem_product.2 ⟨key _ hre, key _ him⟩, rfl⟩

def ext1 (H : ℕ) (u : ∀ j ∈ Finset.Icc 1 H, ℂ) : ℕ → ℂ :=
  fun j => if h : j ∈ Finset.Icc 1 H then u j h else 0

def Aset (ε : ℝ) (H : ℕ) : Finset (ℕ → ℂ) :=
  ((Finset.Icc 1 H).pi fun _ => Vset ε).image (ext1 H)

def Xalpha (ε : ℝ) (H : ℕ) : Finset ((ℕ → ℂ) × (ℕ → ℂ)) := Aset ε H ×ˢ Aset ε H

lemma card_Xalpha (ε : ℝ) (H : ℕ) : (Xalpha ε H).card ≤ (Vset ε).card ^ (2 * H) := by
  have h : (Aset ε H).card ≤ (Vset ε).card ^ H := by
    unfold Aset
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_pi, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
  unfold Xalpha
  rw [Finset.card_product, two_mul, pow_add]
  exact Nat.mul_le_mul h h

lemma XH_mem (a : ℕ) (ε : ℝ) (hε : 0 < ε) (H : ℕ) (g₁ g₂ : ℕ → ℂ)
    (h₁ : ∀ n : ℕ, 1 ≤ n → ‖g₁ n‖ = 1) (h₂ : ∀ n : ℕ, 1 ≤ n → ‖g₂ n‖ = 1) (n : ℕ) :
    XH a ε H g₁ g₂ n ∈ Xalpha ε H := by
  have key : ∀ g : ℕ → ℂ, (∀ n : ℕ, 1 ≤ n → ‖g n‖ = 1) →
      (fun j => if j ∈ Finset.Icc 1 H then gRounded ε g (a * n + j) else 0) ∈ Aset ε H := by
    intro g hg
    unfold Aset
    refine Finset.mem_image.2 ⟨fun j _ => gRounded ε g (a * n + j),
      Finset.mem_pi.2 fun j hj => ?_, ?_⟩
    · have : 1 ≤ a * n + j := by
        have := (Finset.mem_Icc.1 hj).1; omega
      exact roundLattice_mem ε hε _ (hg _ this).le
    · funext j
      unfold ext1
      by_cases hj : j ∈ Finset.Icc 1 H
      · rw [dif_pos hj, if_pos hj]
      · rw [dif_neg hj, if_neg hj]
  unfold XH Xalpha
  exact Finset.mem_product.2 ⟨key g₁ h₁, key g₂ h₂⟩

lemma PHprod_le (ε : ℝ) (H : ℕ) : PHprod ε H ≤ 4 ^ ⌊ε ^ 2 * (H : ℝ)⌋₊ := by
  refine le_trans (Nat.le_of_dvd (primorial_pos _) ?_) (primorial_le_4_pow _)
  unfold PHprod primorial primesPH
  refine Finset.prod_dvd_prod_of_subset _ _ _ fun p hp => ?_
  rw [Finset.mem_filter, Finset.mem_Icc] at hp
  rw [Finset.mem_filter, Finset.mem_range]
  exact ⟨by omega, hp.2⟩

lemma log_PHprod_le (ε : ℝ) (H : ℕ) :
    Real.log (PHprod ε H) ≤ ε ^ 2 * (H : ℝ) * Real.log 4 := by
  have h1 : (0 : ℝ) < PHprod ε H := by exact_mod_cast PHprod_pos ε H
  have h2 : (PHprod ε H : ℝ) ≤ (4 : ℝ) ^ ⌊ε ^ 2 * (H : ℝ)⌋₊ := by exact_mod_cast PHprod_le ε H
  refine (Real.log_le_log h1 h2).trans ?_
  rw [Real.log_pow]
  exact mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity))
    (Real.log_nonneg (by norm_num))

/-! ### Growth of the scales -/

lemma loglog_step (x y : ℝ) (hx : 1 < x) (hxy : x ≤ y) (hd : y - x ≤ 2 * Real.log x) :
    Real.log (Real.log y) - Real.log (Real.log x) ≤ 2 / x := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hlx : 0 < Real.log x := Real.log_pos hx
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have h1 := Real.log_le_sub_one_of_pos (div_pos hly hlx)
  rw [Real.log_div hly.ne' hlx.ne', div_sub_one hlx.ne'] at h1
  have h2 := Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
  rw [Real.log_div hy0.ne' hx0.ne', div_sub_one hx0.ne'] at h2
  refine h1.trans ?_
  rw [div_le_iff₀ hlx]
  refine h2.trans ?_
  refine (div_le_div_of_nonneg_right hd hx0.le).trans_eq ?_
  ring

end EntropyAux

open EntropyAux

set_option maxHeartbeats 1600000 in
/-- Lemma 3.2 of `arXiv:1509.05422`. -/
theorem entropy_decrement : EntropyDecrementStatement := by
  intro a b h ε ha _ hε δ hδ Hm hHm
  obtain ⟨Cv, hCv⟩ : ∃ Cv : ℝ, Cv = Real.log (Vset ε).card := ⟨_, rfl⟩
  have hVne : (Vset ε).Nonempty := ⟨_, roundLattice_mem ε hε 0 (by simp)⟩
  have hV1 : (1 : ℝ) ≤ (Vset ε).card := by exact_mod_cast hVne.card_pos
  have hCv0 : 0 ≤ Cv := hCv ▸ Real.log_nonneg hV1
  have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 4 * ε ^ 2 * Real.log 4 / δ := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  obtain ⟨kf, hkf⟩ : ∃ kf : ℕ → ℕ, kf = fun H : ℕ => ⌈K * Real.log H⌉₊ := ⟨_, rfl⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = max (max 2 (2 * K)) (2 / K) := ⟨_, rfl⟩
  have hΛ2 : 2 ≤ Λ := hΛ ▸ le_trans (le_max_left _ _) (le_max_left _ _)
  have hΛK : 2 * K ≤ Λ := hΛ ▸ le_trans (le_max_right _ _) (le_max_left _ _)
  have hΛK' : 2 / K ≤ Λ := hΛ ▸ le_max_right _ _
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, N₀ = ⌈max (Real.exp Λ) Hm⌉₊ := ⟨_, rfl⟩
  have hN₀e : Real.exp Λ ≤ N₀ := by
    rw [hN₀]; exact le_trans (le_max_left _ _) (Nat.le_ceil _)
  have hN₀m : Hm ≤ N₀ := by rw [hN₀]; exact le_trans (le_max_right _ _) (Nat.le_ceil _)
  have hN₀pos : 0 < N₀ := by
    have : (0 : ℝ) < N₀ := lt_of_lt_of_le (Real.exp_pos _) hN₀e
    exact_mod_cast this
  obtain ⟨S, hS0, hSs⟩ : ∃ S : ℕ → ℕ, S 0 = a * N₀ ∧ ∀ j, S (j + 1) = kf (S j) * S j :=
    ⟨fun j => Nat.rec (a * N₀) (fun _ H => kf H * H) j, rfl, fun _ => rfl⟩
  -- basic facts on the scales
  have hkf2 : ∀ H : ℕ, Λ ≤ Real.log H → 2 ≤ kf H ∧ K * Real.log H ≤ (kf H : ℝ) ∧
      (kf H : ℝ) ≤ 2 * K * Real.log H := by
    intro H hH
    have h1 : 2 ≤ K * Real.log H := by
      have := (div_le_iff₀ hK0).1 (hΛK'.trans hH)
      linarith
    have h2 : K * Real.log H ≤ (kf H : ℝ) := by rw [hkf]; exact Nat.le_ceil _
    refine ⟨?_, h2, ?_⟩
    · have : (2 : ℝ) ≤ (kf H : ℝ) := h1.trans h2
      exact_mod_cast this
    · have h3 : (kf H : ℝ) < K * Real.log H + 1 := by
        rw [hkf]; exact Nat.ceil_lt_add_one (by linarith)
      linarith
  have hlogN : Λ ≤ Real.log N₀ := by
    have := Real.log_le_log (Real.exp_pos _) hN₀e
    rwa [Real.log_exp] at this
  have hSfacts : ∀ j, N₀ ≤ S j ∧ a ∣ S j := by
    intro j
    induction j with
    | zero =>
      rw [hS0]
      exact ⟨Nat.le_mul_of_pos_left _ (by omega), dvd_mul_right _ _⟩
    | succ j ih =>
      have hl : Λ ≤ Real.log (S j) :=
        hlogN.trans (Real.log_le_log (by exact_mod_cast hN₀pos) (by exact_mod_cast ih.1))
      have h2 := (hkf2 (S j) hl).1
      rw [hSs]
      exact ⟨ih.1.trans (Nat.le_mul_of_pos_left _ (by omega)), dvd_mul_of_dvd_right ih.2 _⟩
  have hSpos : ∀ j, (0 : ℝ) < S j := fun j => by
    exact_mod_cast lt_of_lt_of_le hN₀pos (hSfacts j).1
  have hL : ∀ j, Λ ≤ Real.log (S j) := fun j =>
    hlogN.trans (Real.log_le_log (by exact_mod_cast hN₀pos) (by exact_mod_cast (hSfacts j).1))
  have hSmono : Monotone S := by
    refine monotone_nat_of_le_succ fun j => ?_
    have h2 := (hkf2 (S j) (hL j)).1
    rw [hSs]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have hLs : ∀ j, Real.log (S j) + Real.log 2 ≤ Real.log (S (j + 1)) ∧
      Real.log (S (j + 1)) - Real.log (S j) ≤ 2 * Real.log (Real.log (S j)) := by
    intro j
    obtain ⟨h2, _, h4⟩ := hkf2 (S j) (hL j)
    have hk0 : (0 : ℝ) < kf (S j) := by exact_mod_cast (show 0 < kf (S j) by omega)
    have e : Real.log (S (j + 1)) = Real.log (kf (S j)) + Real.log (S j) := by
      rw [hSs, Nat.cast_mul, Real.log_mul hk0.ne' (hSpos j).ne']
    constructor
    · have := Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ kf (S j) by exact_mod_cast h2)
      linarith
    · have hLj : 0 < Real.log (S j) := by linarith [hL j]
      have h5 : (kf (S j) : ℝ) ≤ Real.log (S j) * Real.log (S j) :=
        h4.trans (mul_le_mul_of_nonneg_right (hΛK.trans (hL j)) hLj.le)
      have h6 := Real.log_le_log hk0 h5
      rw [Real.log_mul hLj.ne' hLj.ne'] at h6
      linarith
  -- choose the number of steps
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = Real.log (Real.log (Real.log (S 0))) + 8 * Cv / δ + 1 := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, J = ⌈Real.exp (Real.exp M) / Real.log 2⌉₊ := ⟨_, rfl⟩
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlin : ∀ j : ℕ, (j : ℝ) * Real.log 2 ≤ Real.log (S j) := by
    intro j
    induction j with
    | zero => simp; linarith [hL 0]
    | succ j ih =>
      have := (hLs j).1
      push_cast
      linarith
  have hsum : 4 * Cv / δ < ∑ j ∈ Finset.range J, 1 / Real.log (S j) := by
    have h1 : ∀ n : ℕ, Real.log (Real.log (Real.log (S n))) ≤
        Real.log (Real.log (Real.log (S 0))) + 2 * ∑ j ∈ Finset.range n, 1 / Real.log (S j) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hx : 1 < Real.log (S n) := by linarith [hL n]
        have := loglog_step (Real.log (S n)) (Real.log (S (n + 1))) hx
          (by linarith [(hLs n).1]) (hLs n).2
        rw [Finset.sum_range_succ, mul_add, mul_one_div]
        linarith
    have h2 : Real.exp (Real.exp M) ≤ Real.log (S J) := by
      refine le_trans ?_ (hlin J)
      rw [← div_le_iff₀ hl2, hJ]
      exact Nat.le_ceil _
    have h3 : M ≤ Real.log (Real.log (Real.log (S J))) := by
      have h4 := Real.log_le_log (Real.exp_pos _) h2
      rw [Real.log_exp] at h4
      have h5 := Real.log_le_log (Real.exp_pos _) h4
      rwa [Real.log_exp] at h5
    have h6 := h1 J
    have e : 8 * Cv / δ = 2 * (4 * Cv / δ) := by ring
    linarith
  -- translation tolerance
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ∑ j ∈ Finset.range J,
      (Xalpha ε (S j)).card * PHprod ε (S j) := ⟨_, rfl⟩
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = δ / (4 * ((N : ℝ) + 1)) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  obtain ⟨τ, hτ, hunif⟩ := shannon_unif η hη0
  refine ⟨max Hm (S J), le_max_left _ _, fun Hp hHp => ?_⟩
  refine ⟨max 3 (2 * Real.exp ((S J : ℝ) / τ)),
    lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro A hA x ω g₁ g₂ hAω hωx _ _ _ h₁ h₂
  have hW : (S J : ℝ) / τ ≤ harmonicMass x ω :=
    mass_ge x ω _ (div_nonneg (Nat.cast_nonneg _) hτ.le)
      (le_trans (le_max_right _ _) (hA.trans hAω)) hωx
  have hW0 : 0 < harmonicMass x ω := lt_of_lt_of_le (div_pos (hSpos J) hτ) hW
  obtain ⟨s, hs⟩ : ∃ s : Finset ℕ, s = logSupport x ω := ⟨_, rfl⟩
  have hw : ∀ n ∈ s, 0 < logWeight n := hs ▸ logWeight_pos x ω
  have hsne : s.Nonempty := hs ▸ logSupport_nonempty x ω hW0
  rw [← hs]
  by_contra hcon
  push_neg at hcon
  obtain ⟨E, hE⟩ : ∃ E : ℕ → ℝ, E = fun j =>
      entropyOf s logWeight (XH a ε (S j) g₁ g₂) / (S j : ℝ) := ⟨_, rfl⟩
  have step : ∀ j < J, E (j + 1) ≤ E j - δ / 2 * (1 / Real.log (S j)) := by
    intro j hj
    obtain ⟨H, hH⟩ : ∃ H : ℕ, H = S j := ⟨_, rfl⟩
    obtain ⟨k, hk⟩ : ∃ k : ℕ, k = kf H := ⟨_, rfl⟩
    have hkH : S (j + 1) = k * H := by rw [hSs, hk, hH]
    have haH : a ∣ H := hH ▸ (hSfacts j).2
    have hHpos : (0 : ℝ) < H := hH ▸ hSpos j
    have hHpos' : 0 < H := by exact_mod_cast hHpos
    have hLH : Λ ≤ Real.log H := hH ▸ hL j
    have hLH0 : 0 < Real.log H := by linarith
    obtain ⟨hk2, hk3, _⟩ := hkf2 H hLH
    rw [← hk] at hk2 hk3
    have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hkHJ : k * H ≤ S J := hkH ▸ hSmono (by omega)
    have hHHp : (H : ℝ) ≤ Hp := by
      have h1 : H ≤ S J := hH ▸ hSmono (by omega)
      have h2 : (H : ℝ) ≤ S J := by exact_mod_cast h1
      exact h2.trans ((le_max_right _ _).trans hHp)
    have hmH : Hm ≤ (H : ℝ) := hN₀m.trans (by exact_mod_cast (hH ▸ (hSfacts j).1))
    have hI := hcon H hmH hHHp haH
    obtain ⟨X, hX⟩ : ∃ X : ℕ → (ℕ → ℂ) × (ℕ → ℂ), X = XH a ε H g₁ g₂ := ⟨_, rfl⟩
    obtain ⟨Y, hY⟩ : ∃ Y : ℕ → ZMod (PHprod ε H), Y = YH ε H := ⟨_, rfl⟩
    rw [← hX, ← hY] at hI
    -- decomposition into blocks
    have h1 : entropyOf s logWeight (XH a ε (k * H) g₁ g₂) ≤
        entropyOf s logWeight
          (fun n => ((List.range k).map (fun i => X (n + i * (H / a))), Y n)) := by
      refine entropy_mono hw _ _ fun n m hnm => ?_
      have hl : (List.range k).map (fun i => X (n + i * (H / a))) =
          (List.range k).map (fun i => X (m + i * (H / a))) := (Prod.mk.inj hnm).1
      rw [List.map_inj_left] at hl
      have key : ∀ g : ℕ → ℂ, ∀ j ∈ Finset.Icc 1 (k * H),
          (∀ i < k, ∀ j' ∈ Finset.Icc 1 H, gRounded ε g (a * (n + i * (H / a)) + j') =
            gRounded ε g (a * (m + i * (H / a)) + j')) →
          gRounded ε g (a * n + j) = gRounded ε g (a * m + j) := by
        intro g t ht hg
        rw [Finset.mem_Icc] at ht
        obtain ⟨i, hi⟩ : ∃ i : ℕ, i = (t - 1) / H := ⟨_, rfl⟩
        obtain ⟨r, hr⟩ : ∃ r : ℕ, r = (t - 1) % H := ⟨_, rfl⟩
        have hdm : H * i + r = t - 1 := by rw [hi, hr]; exact Nat.div_add_mod _ _
        have hrH : r < H := hr ▸ Nat.mod_lt _ hHpos'
        have hik : i < k := by
          rw [hi, Nat.div_lt_iff_lt_mul hHpos']
          omega
        have h2 := hg i hik (r + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
        have haq : a * (H / a) = H := Nat.mul_div_cancel' haH
        have e : ∀ u : ℕ, a * (u + i * (H / a)) + (r + 1) = a * u + t := by
          intro u
          have h3 : a * (i * (H / a)) = H * i := by
            rw [← mul_assoc, mul_comm a i, mul_assoc, haq, mul_comm]
          rw [mul_add, h3]
          omega
        rwa [e, e] at h2
      unfold XH
      refine Prod.ext ?_ ?_
      · funext t
        dsimp only
        split_ifs with ht
        · refine key g₁ t ht fun i hi j' hj' => ?_
          have h2 := congrFun (congrArg Prod.fst (hl i (List.mem_range.2 hi))) j'
          simp only [hX, XH, if_pos hj'] at h2
          exact h2
        · rfl
      · funext t
        dsimp only
        split_ifs with ht
        · refine key g₂ t ht fun i hi j' hj' => ?_
          have h2 := congrFun (congrArg Prod.snd (hl i (List.mem_range.2 hi))) j'
          simp only [hX, XH, if_pos hj'] at h2
          exact h2
        · rfl
    have h2 := entropy_list_le hw hsne (fun i n => X (n + i * (H / a))) Y k
    obtain ⟨G, hG⟩ : ∃ G : ℕ → ((ℕ → ℂ) × (ℕ → ℂ)) × ZMod (PHprod ε H),
        G = fun n => (X n, Y n) := ⟨_, rfl⟩
    have h3 : ∀ i < k, entropyOf s logWeight (fun n => (X (n + i * (H / a)), Y n)) ≤
        entropyOf s logWeight G + δ / 4 := by
      intro i hi
      obtain ⟨m, hm⟩ : ∃ m : ℕ, m = i * (H / a) := ⟨_, rfl⟩
      rw [← hm]
      have h4 : entropyOf s logWeight (fun n => (X (n + m), Y n)) ≤
          entropyOf s logWeight (fun n => G (n + m)) := by
        refine entropy_mono hw _ _ fun n n' hnn => ?_
        rw [hG] at hnn
        obtain ⟨e1, e2⟩ := Prod.mk.inj hnn
        refine Prod.ext e1 ?_
        show Y n = Y n'
        rw [hY] at e2 ⊢
        unfold YH at e2 ⊢
        push_cast at e2
        exact add_right_cancel e2
      obtain ⟨T, hT⟩ : ∃ T : Finset (((ℕ → ℂ) × (ℕ → ℂ)) × ZMod (PHprod ε H)),
          T = Xalpha ε H ×ˢ Finset.univ := ⟨_, rfl⟩
      have hGT : ∀ n, G n ∈ T := by
        intro n
        rw [hT, hG]
        exact Finset.mem_product.2 ⟨hX ▸ XH_mem a ε hε H g₁ g₂ h₁ h₂ n, Finset.mem_univ _⟩
      have hmle : m ≤ S J := by
        refine le_trans ?_ hkHJ
        rw [hm]
        exact Nat.mul_le_mul hi.le (Nat.div_le_self _ _)
      have hmW : (m : ℝ) / harmonicMass x ω ≤ τ := by
        rw [div_le_iff₀ hW0]
        have h5 : (m : ℝ) ≤ S J := by exact_mod_cast hmle
        have h6 := (div_le_iff₀ hτ).1 hW
        linarith
      have h7 : entropyOf s logWeight (fun n => G (n + m)) ≤
          entropyOf s logWeight G + (T.card : ℝ) * η := by
        rw [entropy_eq_sum_superset (fun n => G (n + m)) T (fun n _ => hGT _),
          entropy_eq_sum_superset G T (fun n _ => hGT _), ← nsmul_eq_mul, ← Finset.sum_const,
          ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun v _ => ?_
        refine hunif _ _ (probOf_nonneg hw _ _) (probOf_le_one hw _ _)
          (probOf_nonneg hw _ _) (probOf_le_one hw _ _) ?_
        rw [hs]
        exact (probOf_shift x ω G m v hW0).trans hmW
      have h8 : T.card ≤ N := by
        rw [hN, hT, Finset.card_product, Finset.card_univ, ZMod.card, hH]
        exact Finset.single_le_sum
          (f := fun j => (Xalpha ε (S j)).card * PHprod ε (S j))
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hj)
      have h9 : (T.card : ℝ) * η ≤ δ / 4 := by
        have h10 : (T.card : ℝ) ≤ (N : ℝ) + 1 := by
          have : (T.card : ℝ) ≤ N := by exact_mod_cast h8
          linarith
        refine (mul_le_mul_of_nonneg_right h10 hη0.le).trans_eq ?_
        rw [hη]
        field_simp
        ring
      linarith
    have h4 : entropyOf s logWeight (XH a ε (k * H) g₁ g₂) ≤
        entropyOf s logWeight Y +
          (k : ℝ) * (entropyOf s logWeight X - δ * (H : ℝ) / Real.log H + δ / 4) := by
      refine (h1.trans h2).trans (add_le_add le_rfl ?_)
      have h5 : ∑ i ∈ Finset.range k,
            (entropyOf s logWeight (fun n => (X (n + i * (H / a)), Y n)) -
              entropyOf s logWeight Y) ≤
          ∑ _i ∈ Finset.range k,
            (entropyOf s logWeight X - δ * (H : ℝ) / Real.log H + δ / 4) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have h6 := h3 i (Finset.mem_range.1 hi)
        have h7 : mutualInfoOf s logWeight X Y =
            entropyOf s logWeight X + entropyOf s logWeight Y - entropyOf s logWeight G := by
          rw [hG]; rfl
        linarith
      rwa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h5
    have h5 : entropyOf s logWeight Y ≤ ε ^ 2 * (H : ℝ) * Real.log 4 := by
      refine (entropy_le_log_card hw hsne Y Finset.univ (fun n _ => Finset.mem_univ _)).trans ?_
      rw [Finset.card_univ, ZMod.card]
      exact log_PHprod_le ε H
    have hkK : ε ^ 2 * Real.log 4 / k ≤ δ / 4 / Real.log H := by
      rw [div_le_div_iff₀ hkpos hLH0]
      have h6 := mul_le_mul_of_nonneg_left hk3 (show 0 ≤ δ / 4 by positivity)
      have e : δ / 4 * (K * Real.log H) = ε ^ 2 * Real.log 4 * Real.log H := by
        rw [hK]; field_simp; ring
      linarith
    have hHL : δ / 4 / (H : ℝ) ≤ δ / 4 / Real.log H := by
      refine div_le_div_of_nonneg_left (by positivity) hLH0 ?_
      exact Real.log_le_self hHpos.le
    have h6 : E (j + 1) = entropyOf s logWeight (XH a ε (k * H) g₁ g₂) / ((k : ℝ) * H) := by
      rw [hE]; simp only [hkH, Nat.cast_mul]
    have h7 : E j = entropyOf s logWeight X / (H : ℝ) := by
      rw [hE, hX, hH]
    have h8 : E (j + 1) ≤ ε ^ 2 * Real.log 4 / k + E j - δ / Real.log H + δ / 4 / H := by
      rw [h6, h7, div_le_iff₀ (mul_pos hkpos hHpos)]
      have e : (ε ^ 2 * Real.log 4 / k + entropyOf s logWeight X / (H : ℝ) - δ / Real.log H +
            δ / 4 / H) * ((k : ℝ) * H) =
          ε ^ 2 * (H : ℝ) * Real.log 4 +
            (k : ℝ) * (entropyOf s logWeight X - δ * (H : ℝ) / Real.log H + δ / 4) := by
        field_simp
        ring
      linarith
    rw [← hH]
    have e : δ / 2 * (1 / Real.log H) =
        δ / Real.log H - δ / 4 / Real.log H - δ / 4 / Real.log H := by ring
    linarith
  have tele : ∀ n ≤ J, E n ≤ E 0 - δ / 2 * ∑ j ∈ Finset.range n, 1 / Real.log (S j) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := ih (by omega)
      have h2 := step n (by omega)
      rw [Finset.sum_range_succ, mul_add]
      linarith
  have hEJ : 0 ≤ E J := by
    rw [hE]
    exact div_nonneg (entropy_nonneg hw _) (Nat.cast_nonneg _)
  have hE0 : E 0 ≤ 2 * Cv := by
    rw [hE]
    simp only
    rw [div_le_iff₀ (hSpos 0)]
    have h1 := entropy_le_log_card hw hsne (XH a ε (S 0) g₁ g₂) (Xalpha ε (S 0))
      (fun n _ => XH_mem a ε hε _ g₁ g₂ h₁ h₂ n)
    have h2 : (Xalpha ε (S 0)).Nonempty := ⟨_, XH_mem a ε hε (S 0) g₁ g₂ h₁ h₂ 0⟩
    have h3 : ((Xalpha ε (S 0)).card : ℝ) ≤ ((Vset ε).card : ℝ) ^ (2 * S 0) := by
      exact_mod_cast card_Xalpha ε (S 0)
    have h4 := Real.log_le_log (by exact_mod_cast h2.card_pos) h3
    rw [Real.log_pow, ← hCv] at h4
    push_cast at h4
    linarith
  have h1 := tele J le_rfl
  have h2 := mul_lt_mul_of_pos_left hsum (show 0 < δ / 2 by positivity)
  have e : δ / 2 * (4 * Cv / δ) = 2 * Cv := by field_simp; ring
  linarith

set_option maxHeartbeats 1600000 in
/-- Lemma 3.3 of `arXiv:1509.05422`. -/
theorem weak_uniform : WeakUniformStatement := by
  intro a b h ε _ _ hε δ hδ
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 2 * Real.log 2 / ε ^ 7 := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  refine ⟨δ * ε ^ 7 / 2, by positivity, max 2 ((4 * c / δ) ^ 2),
    le_trans (by norm_num) (le_max_left _ _), ?_⟩
  intro Hm hHm Hp hHp
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = 4 ^ ⌊ε ^ 2 * Hp⌋₊ := ⟨_, rfl⟩
  refine ⟨max 3 (2 * Real.exp ((M : ℝ) ^ 2)), lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro A hA x ω g₁ g₂ hAω hωx _ _ _ _ _ H hmH hHpH _ xval hgood F hF
  have hH2 : (2 : ℝ) ≤ H := le_trans (le_max_left _ _) (hHm.trans hmH)
  have hHc : (4 * c / δ) ^ 2 ≤ H := le_trans (le_max_right _ _) (hHm.trans hmH)
  have hHpos : (0 : ℝ) < H := by linarith
  have hlH : 0 < Real.log H := Real.log_pos (by linarith)
  have hW : (M : ℝ) ^ 2 ≤ harmonicMass x ω :=
    mass_ge x ω _ (by positivity) (le_trans (le_max_right _ _) (hA.trans hAω)) hωx
  have hM1 : (1 : ℝ) ≤ M := by
    have : 0 < M := hM ▸ pow_pos (by norm_num) _
    exact_mod_cast this
  have hW0 : 0 < harmonicMass x ω := lt_of_lt_of_le (by positivity) hW
  obtain ⟨s, hs⟩ : ∃ s : Finset ℕ, s = logSupport x ω := ⟨_, rfl⟩
  have hw : ∀ n ∈ s, 0 < logWeight n := hs ▸ logWeight_pos x ω
  have hsne : s.Nonempty := hs ▸ logSupport_nonempty x ω hW0
  rw [← hs] at hgood ⊢
  obtain ⟨X, hX⟩ : ∃ X : ℕ → (ℕ → ℂ) × (ℕ → ℂ), X = XH a ε H g₁ g₂ := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → ZMod (PHprod ε H), Y = YH ε H := ⟨_, rfl⟩
  rw [← hX, ← hY] at hgood ⊢
  obtain ⟨P, hP⟩ : ∃ P : ℕ, P = PHprod ε H := ⟨_, rfl⟩
  have hPpos : 0 < P := hP ▸ PHprod_pos ε H
  have hPR : (0 : ℝ) < P := by exact_mod_cast hPpos
  have hPM : (P : ℝ) ≤ M := by
    have : P ≤ M := by
      rw [hP, hM]
      refine (PHprod_le ε H).trans (Nat.pow_le_pow_right (by norm_num) (Nat.floor_mono ?_))
      exact mul_le_mul_of_nonneg_left hHpH (by positivity)
    exact_mod_cast this
  have hcard : Fintype.card (ZMod (PHprod ε H)) = P := by rw [ZMod.card, hP]
  -- `Y` is nearly uniformly distributed
  have hsum1 : ∑ r : ZMod (PHprod ε H), probOf s logWeight Y r = 1 := by
    rw [← sum_probOf hw hsne Y]
    refine (Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_).symm
    exact probOf_eq_zero Y hr
  have hpr : ∀ r : ZMod (PHprod ε H), probOf s logWeight Y r ≤ 2 / P := by
    intro r
    have hdiff : ∀ r' : ZMod (PHprod ε H),
        probOf s logWeight Y r - (P : ℝ) / harmonicMass x ω ≤ probOf s logWeight Y r' := by
      intro r'
      obtain ⟨m, hm⟩ : ∃ m : ℕ, m = (r - r').val := ⟨_, rfl⟩
      have hmP : m ≤ P := by rw [hm, hP]; exact (ZMod.val_lt _).le
      have hcast : (m : ZMod (PHprod ε H)) = r - r' := by rw [hm, ZMod.natCast_zmod_val]
      have h1 := probOf_shift x ω Y m r hW0
      rw [← hs] at h1
      have h2 : probOf s logWeight (fun n => Y (n + m)) r = probOf s logWeight Y r' := by
        have e : ∀ n : ℕ, (Y (n + m) = r) ↔ (Y n = r') := by
          intro n
          rw [hY]
          unfold YH
          rw [Nat.cast_add, hcast]
          constructor
          · intro h3; linear_combination h3
          · intro h3; linear_combination h3
        unfold probOf
        congr 1
        refine Finset.sum_congr ?_ fun _ _ => rfl
        exact Finset.filter_congr fun n _ => e n
      rw [h2] at h1
      have h3 : (m : ℝ) / harmonicMass x ω ≤ P / harmonicMass x ω :=
        div_le_div_of_nonneg_right (by exact_mod_cast hmP) hW0.le
      linarith [(abs_le.1 h1).1]
    have h1 := Finset.sum_le_sum (s := Finset.univ) fun r' _ => hdiff r'
    rw [hsum1, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul] at h1
    have h2 : (P : ℝ) * (P / harmonicMass x ω) ≤ 1 := by
      rw [mul_div_assoc', div_le_one hW0]
      have := mul_le_mul hPM hPM hPR.le (by positivity : (0 : ℝ) ≤ M)
      rw [pow_two] at hW
      exact this.trans hW
    rw [le_div_iff₀ hPR]
    rw [mul_sub] at h1
    linarith
  have hHY : Real.log P - Real.log 2 ≤ entropyOf s logWeight Y := by
    rw [entropy_eq hw]
    have e : Real.log P - Real.log 2 =
        ∑ n ∈ s, logWeight n / (∑ m ∈ s, logWeight m) * (Real.log P - Real.log 2) := by
      rw [← Finset.sum_mul, sum_mu hw hsne, one_mul]
    rw [e]
    refine Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_left ?_
      (div_nonneg (hw n hn).le (Finset.sum_nonneg fun m hm => (hw m hm).le))
    have h1 := Real.log_le_log (probOf_pos hw Y hn) (hpr (Y n))
    rw [Real.log_div (by norm_num) hPR.ne'] at h1
    linarith
  -- conditioning on `X = xval`
  obtain ⟨s', hs'⟩ : ∃ s' : Finset ℕ, s' = s.filter (fun n => X n = xval) := ⟨_, rfl⟩
  have hcp : condProb s logWeight X xval (fun n => Y n ∈ F) =
      (∑ n ∈ s', if Y n ∈ F then logWeight n else 0) / (∑ n ∈ s', logWeight n) := by
    unfold condProb
    rw [← Finset.sum_filter, hs']
    congr 2
    ext n
    simp [and_assoc]
  rw [hcp]
  rcases s'.eq_empty_or_nonempty with hemp | hne
  · rw [hemp]; simp; exact hδ.le
  rcases F.eq_empty_or_nonempty with hFe | hFne
  · rw [hFe]; simp; exact hδ.le
  have hw' : ∀ n ∈ s', 0 < logWeight n := by
    intro n hn
    rw [hs'] at hn
    exact hw n (Finset.mem_filter.1 hn).1
  have hce : condEntropyAt s logWeight X Y xval = entropyOf s' logWeight Y := by
    unfold condEntropyAt
    rw [entropy_eq_sum_superset Y Finset.univ (fun n _ => Finset.mem_univ _),
      entropy_eq_sum_superset Y Finset.univ (fun n _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun r _ => congrArg _ ?_
    unfold probOf
    rw [hs', ← Finset.sum_filter, ← Finset.sum_filter, Finset.filter_comm]
  rw [hce] at hgood
  have hFc : (0 : ℝ) < F.card := by exact_mod_cast hFne.card_pos
  obtain ⟨q, hq⟩ : ∃ q : ZMod (PHprod ε H) → ℝ,
      q = fun r => if r ∈ F then (2 * (F.card : ℝ))⁻¹ else (2 * (P : ℝ))⁻¹ := ⟨_, rfl⟩
  have hq0 : ∀ r, 0 < q r := by
    intro r
    rw [hq]
    dsimp only
    split_ifs <;> positivity
  have hqsum : ∑ r : ZMod (PHprod ε H), q r ≤ 1 := by
    rw [hq, Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have h1 : Finset.univ.filter (fun r => r ∈ F) = F := by ext; simp
    have h2 : (Finset.univ.filter (fun r => r ∉ F)).card ≤ P :=
      (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, hcard])
    rw [h1]
    have h3 : (F.card : ℝ) * (2 * (F.card : ℝ))⁻¹ = 1 / 2 := by
      field_simp
      ring
    have h4 : ((Finset.univ.filter (fun r => r ∉ F)).card : ℝ) * (2 * (P : ℝ))⁻¹ ≤ 1 / 2 := by
      refine (mul_le_mul_of_nonneg_right
        (show ((Finset.univ.filter (fun r => r ∉ F)).card : ℝ) ≤ P by exact_mod_cast h2)
        (by positivity)).trans_eq ?_
      field_simp
      ring
    linarith
  have hgib : entropyOf s' logWeight Y ≤
      ∑ n ∈ s', logWeight n / (∑ m ∈ s', logWeight m) * (-Real.log (q (Y n))) := by
    refine gibbs hw' hne Y (fun n => q (Y n)) (fun n _ => hq0 _) ?_
    refine (expect_comp Y (fun r => q r / probOf s' logWeight Y r)).le.trans ?_
    refine le_trans ?_ hqsum
    refine le_trans (Finset.sum_le_sum (g := q) fun r hr => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun r _ _ => (hq0 r).le)
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hr
    rw [mul_div_cancel₀ _ (probOf_pos hw' Y hn).ne']
  have hlogF : Real.log F.card ≤ Real.log P - ε ^ 7 * (H : ℝ) / Real.log H := by
    have h1 := Real.log_le_log hFc hF
    have ePR : (PHprod ε H : ℝ) = (P : ℝ) := by rw [hP]
    rw [ePR, Real.log_mul (Real.exp_pos _).ne' hPR.ne', Real.log_exp] at h1
    linarith
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (∑ n ∈ s', if Y n ∈ F then logWeight n else 0) /
      (∑ n ∈ s', logWeight n) := ⟨_, rfl⟩
  rw [← hp]
  have hp0 : 0 ≤ p := by
    rw [hp]
    refine div_nonneg (Finset.sum_nonneg fun n hn => ?_)
      (Finset.sum_nonneg fun n hn => (hw' n hn).le)
    split_ifs
    · exact (hw' n hn).le
    · exact le_rfl
  have hbound : ∑ n ∈ s', logWeight n / (∑ m ∈ s', logWeight m) * (-Real.log (q (Y n))) =
      (Real.log 2 + Real.log P) - (Real.log P - Real.log F.card) * p := by
    have e : ∀ n ∈ s', logWeight n / (∑ m ∈ s', logWeight m) * (-Real.log (q (Y n))) =
        logWeight n / (∑ m ∈ s', logWeight m) * (Real.log 2 + Real.log P) -
          (Real.log P - Real.log F.card) *
            ((if Y n ∈ F then logWeight n else 0) / (∑ m ∈ s', logWeight m)) := by
      intro n _
      rw [hq]
      dsimp only
      split_ifs
      · rw [Real.log_inv, neg_neg, Real.log_mul (by norm_num) hFc.ne']
        ring
      · rw [Real.log_inv, neg_neg, Real.log_mul (by norm_num) hPR.ne']
        ring
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_mu hw' hne,
      one_mul, ← Finset.mul_sum, ← Finset.sum_div, ← hp]
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = ε ^ 7 * (H : ℝ) / Real.log H := ⟨_, rfl⟩
  have hD0 : 0 < D := by rw [hD]; positivity
  have h1 : D * p ≤ (Real.log P - Real.log F.card) * p := by
    refine mul_le_mul_of_nonneg_right ?_ hp0
    rw [hD]; linarith
  have h2 : δ * ε ^ 7 / 2 * (H : ℝ) / Real.log H = δ / 2 * D := by rw [hD]; ring
  have h3 : D * p ≤ 2 * Real.log 2 + δ / 2 * D := by
    have := hgib.trans_eq hbound
    linarith
  have h4 : 2 * Real.log 2 ≤ δ / 2 * D := by
    have hsq : (0 : ℝ) < Real.sqrt H := Real.sqrt_pos.2 hHpos
    have hlog : Real.log H ≤ 2 * Real.sqrt H := by
      have := Real.log_le_sub_one_of_pos hsq
      rw [Real.log_sqrt hHpos.le] at this
      linarith
    have h5 : 4 * c / δ ≤ Real.sqrt H := by
      have := Real.sqrt_le_sqrt hHc
      rwa [Real.sqrt_sq (by positivity)] at this
    have h6 : 4 * c ≤ δ * Real.sqrt H := by
      have := (div_le_iff₀ hδ).1 h5
      linarith
    have h7 : c * Real.log H ≤ δ / 2 * H := by
      have h8 := mul_le_mul_of_nonneg_left hlog hc0.le
      have h9 := mul_le_mul_of_nonneg_right h6 hsq.le
      have h10 : Real.sqrt H * Real.sqrt H = H := Real.mul_self_sqrt hHpos.le
      rw [mul_assoc δ, h10] at h9
      linarith
    have e1 : 2 * Real.log 2 = c * ε ^ 7 := by rw [hc]; field_simp
    have e2 : δ / 2 * D = δ / 2 * H * ε ^ 7 / Real.log H := by rw [hD]; ring
    rw [e1, e2, le_div_iff₀ hlH]
    have := mul_le_mul_of_nonneg_right h7 (show (0 : ℝ) ≤ ε ^ 7 by positivity)
    linarith
  have h5 : D * p ≤ D * δ := by linarith
  exact le_of_mul_le_mul_left h5 hD0

end

end ErdosDiscrepancy.Impl.LogAveragedElliott
