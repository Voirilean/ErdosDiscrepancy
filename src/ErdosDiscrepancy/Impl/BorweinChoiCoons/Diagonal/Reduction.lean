import ErdosDiscrepancy.Impl.BorweinChoiCoons.Diagonal.Cancellation

/-!
# Reinstating bad classes, `H → H₁` reduction, and the diagonal lower bound (`§4`)

This module completes the proof of `ContraFalseUniform` (and hence `contra_false`) from
`arXiv:1509.05363` §4:
1. From the hypothesis `(4.6)` at scale `(H, k)` (with `2 H q ≤ 2^k` and `4 H ≤ q^k`), we pass
   to the shorter scale `H₁ = ⌊H^{1/8}⌋` via right-anchored differencing `∑_{1}^{L} = ∑_{1}^{L+H'}
   - ∑_{1}^{H'}` averaged over `H' ∈ [H+1, 2H - 2H₁]`, obtaining a uniform bound on the
   `M`-periodic truncation `FMod g χ t M` over ALL residue classes `a ∈ [1, M]` (where `M = q^k`
   for odd `q`, and `M = 2^{k-2} q_odd^k` for even `q`, using a quarter-interval `S₁` mod `2^k`
   to bypass `2`-bad classes while remaining exactly uniform mod `M`).
2. Applying Granville's perfect cancellation (`sum_norm_sq_FMod_eq_diag`), retaining `d = q^i` for
   `i < N`, differencing `L ↦ L + q^i` for `L ∈ [H₁ + 1, H₁ + H₁/2]`, and evaluating each
   short block sum `∑_{L < m ≤ L + q^i} chiPart q χ (q^i) (a + m)` exactly via periodicity gives
   `N ≤ 12 q (32 K' + 2)`, contradicting our choice of `N`.
-/

noncomputable section

open scoped BigOperators Classical
open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Impl.BorweinChoiCoons
open ErdosDiscrepancy.Impl.BorweinChoiCoons.Diagonal

namespace ErdosDiscrepancy.Impl.BorweinChoiCoons.Diagonal

/-! ### Elementary arithmetic and periodic sum helpers -/

lemma norm_sq_sub_le (x y : ℂ) : ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have htri : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
  have hsq : ‖x - y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

lemma pow_two_cube_le_pow_three_sq (k : ℕ) : (2 ^ k) ^ 3 ≤ (3 ^ k) ^ 2 := by
  calc (2 ^ k) ^ 3 = (2 ^ 3) ^ k := by rw [← pow_mul, mul_comm, pow_mul]
    _ = 8 ^ k := by norm_num
    _ ≤ 9 ^ k := Nat.pow_le_pow_left (by norm_num) k
    _ = (3 ^ 2) ^ k := by norm_num
    _ = (3 ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]

lemma iter_sqrt_pow_eight_le (H : ℕ) : (Nat.sqrt (Nat.sqrt (Nat.sqrt H))) ^ 8 ≤ H := by
  set a := Nat.sqrt (Nat.sqrt (Nat.sqrt H))
  have h1 : a ^ 2 ≤ Nat.sqrt (Nat.sqrt H) := by
    simpa [sq] using Nat.sqrt_le (Nat.sqrt (Nat.sqrt H))
  have h2 : (a ^ 2) ^ 2 ≤ Nat.sqrt H :=
    (Nat.pow_le_pow_left h1 2).trans (by simpa [sq] using Nat.sqrt_le (Nat.sqrt H))
  have h3 : ((a ^ 2) ^ 2) ^ 2 ≤ H :=
    (Nat.pow_le_pow_left h2 2).trans (by simpa [sq] using Nat.sqrt_le H)
  simpa [← pow_mul] using h3

lemma le_iter_sqrt {m H : ℕ} (h : m ^ 8 ≤ H) : m ≤ Nat.sqrt (Nat.sqrt (Nat.sqrt H)) := by
  have h1 : m ^ 4 ≤ Nat.sqrt H := Nat.le_sqrt.mpr (by simpa [← pow_add] using h)
  have h2 : m ^ 2 ≤ Nat.sqrt (Nat.sqrt H) := Nat.le_sqrt.mpr (by simpa [← pow_add] using h1)
  exact Nat.le_sqrt.mpr (by simpa [sq] using h2)

lemma periodic_add_mul {β : Type*} {M : ℕ} (f : ℕ → β) (hf : ∀ n, f (n + M) = f n)
    (n c : ℕ) : f (n + M * c) = f n := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Nat.mul_succ, ← add_assoc, hf, ih]

lemma periodic_mod {β : Type*} {M : ℕ} (f : ℕ → β) (hf : ∀ n, f (n + M) = f n)
    (n : ℕ) : f (n % M) = f n := by
  have := periodic_add_mul f hf (n % M) (n / M)
  rw [Nat.mod_add_div] at this
  exact this.symm

lemma periodic_of_dvd {β : Type*} {P M : ℕ} (f : ℕ → β) (hf : ∀ n, f (n + P) = f n)
    (hPM : P ∣ M) (n : ℕ) : f (n + M) = f n := by
  obtain ⟨c, rfl⟩ := hPM
  exact periodic_add_mul f hf n c

lemma sum_Icc_shift_periodic {β : Type*} [AddCommMonoid β] {M : ℕ} (hM : 1 ≤ M)
    (f : ℕ → β) (hf : ∀ n, f (n + M) = f n) (s : ℕ) :
    ∑ a ∈ Finset.Icc 1 M, f (a + s) = ∑ a ∈ Finset.Icc 1 M, f a := by
  haveI : NeZero M := ⟨by omega⟩
  let g : ZMod M → β := fun x => f x.val
  have hfg : ∀ n : ℕ, f n = g (n : ZMod M) := fun n => by
    dsimp only [g]
    rw [ZMod.val_natCast, periodic_mod f hf]
  simp_rw [hfg, Nat.cast_add]
  rw [sum_Icc_eq_sum_zmod (fun x : ZMod M => g (x + (s : ZMod M))),
    sum_Icc_eq_sum_zmod g]
  exact Equiv.sum_comp (Equiv.addRight (s : ZMod M)) g

lemma sum_Icc_eq_sum_range_of_periodic {β : Type*} [AddCommMonoid β] {P : ℕ} (hP : 1 ≤ P)
    (f : ℕ → β) (hf : ∀ n, f (n + P) = f n) :
    ∑ a ∈ Finset.Icc 1 P, f a = ∑ x ∈ Finset.range P, f x := by
  haveI : NeZero P := ⟨by omega⟩
  let g : ZMod P → β := fun x => f x.val
  have hfg : ∀ n : ℕ, f n = g (n : ZMod P) := fun n => by
    dsimp only [g]
    rw [ZMod.val_natCast, periodic_mod f hf]
  simp_rw [hfg]
  rw [sum_Icc_eq_sum_zmod g]
  symm
  refine Finset.sum_bij (fun x _ => (x : ZMod P)) (fun _ _ => Finset.mem_univ _) ?_ ?_
    (fun _ _ => rfl)
  · intro a ha b hb hab
    rw [Finset.mem_range] at ha hb
    have hmod := congrArg ZMod.val hab
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod
  · intro x _
    exact ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩

lemma sum_Icc_eq_mul_sum_range_of_periodic {P M : ℕ} (hP : 1 ≤ P) (hPM : P ∣ M)
    (f : ℕ → ℝ) (hf : ∀ n, f (n + P) = f n) :
    ∑ a ∈ Finset.Icc 1 M, f a = ((M / P : ℕ) : ℝ) * ∑ x ∈ Finset.range P, f x := by
  obtain ⟨c, rfl⟩ := hPM
  rw [Nat.mul_div_cancel_left c (by omega : 0 < P)]
  induction c with
  | zero => simp
  | succ c ih =>
    have hsplit : Finset.Icc 1 (P * (c + 1)) =
        Finset.Icc 1 (P * c) ∪ Finset.Icc (P * c + 1) (P * (c + 1)) := by
      ext a
      simp only [Finset.mem_Icc, Finset.mem_union]
      rw [Nat.mul_succ]
      omega
    have hdisj : Disjoint (Finset.Icc 1 (P * c)) (Finset.Icc (P * c + 1) (P * (c + 1))) := by
      rw [Finset.disjoint_left]
      intro a h1 h2
      rw [Finset.mem_Icc] at h1 h2
      omega
    rw [hsplit, Finset.sum_union hdisj, ih]
    have hshift : ∑ a ∈ Finset.Icc (P * c + 1) (P * (c + 1)), f a =
        ∑ a ∈ Finset.Icc 1 P, f a := by
      refine Finset.sum_bij (fun a _ => a - P * c) ?_ ?_ ?_ ?_
      · intro a ha
        dsimp only
        rw [Finset.mem_Icc] at ha ⊢
        rw [Nat.mul_succ] at ha
        omega
      · intro a₁ ha₁ a₂ ha₂ heq
        dsimp only at heq
        rw [Finset.mem_Icc] at ha₁ ha₂
        omega
      · intro b hb
        rw [Finset.mem_Icc] at hb
        refine ⟨b + P * c, Finset.mem_Icc.mpr ⟨by omega, by rw [Nat.mul_succ]; omega⟩, ?_⟩
        dsimp only; omega
      · intro a ha
        dsimp only
        rw [Finset.mem_Icc] at ha
        have haeq : a = (a - P * c) + P * c := by omega
        conv_lhs => rw [haeq]
        exact periodic_add_mul f hf (a - P * c) c
    rw [hshift, sum_Icc_eq_sum_range_of_periodic hP f hf]
    push_cast
    ring

lemma card_Icc_dvd_shift {M d : ℕ} (hd : 1 ≤ d) (hdM : d ∣ M) (m : ℕ) :
    ((Finset.Icc 1 M).filter (fun a => d ∣ a + m)).card = M / d := by
  rcases Nat.eq_zero_or_pos M with rfl | hMpos
  · simp
  have hper : ∀ n, (if d ∣ n + M then (1 : ℕ) else 0) = (if d ∣ n then 1 else 0) := fun n => by
    have hiff : d ∣ n + M ↔ d ∣ n :=
      ⟨fun h => (Nat.dvd_add_left hdM).mp h, fun h => dvd_add h hdM⟩
    simp [hiff]
  rw [Finset.card_filter,
    sum_Icc_shift_periodic hMpos (fun n => if d ∣ n then (1 : ℕ) else 0) hper m,
    ← Finset.card_filter]
  have hcard : ((Finset.Icc 1 M).filter (fun a => d ∣ a)).card = (Finset.Icc 1 (M / d)).card := by
    refine Finset.card_bij (fun a _ => a / d) ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter, Finset.mem_Icc] at ha
      rw [Finset.mem_Icc]
      exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) ha.2) hd, Nat.div_le_div_right ha.1.2⟩
    · intro a₁ ha₁ a₂ ha₂ heq
      dsimp only at heq
      rw [Finset.mem_filter] at ha₁ ha₂
      rw [← Nat.mul_div_cancel' ha₁.2, ← Nat.mul_div_cancel' ha₂.2, heq]
    · intro b hb
      rw [Finset.mem_Icc] at hb
      have hbd : d * b ≤ M := by
        calc d * b ≤ d * (M / d) := Nat.mul_le_mul_left d hb.2
          _ = M := Nat.mul_div_cancel' hdM
      refine ⟨d * b, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, hbd⟩, dvd_mul_right d b⟩,
        Nat.mul_div_cancel_left b hd⟩
  rw [hcard, Nat.card_Icc]
  exact Nat.add_sub_cancel (M / d) 1

/-! ### Periodicity of `GoodClass` and right-anchored differencing -/

lemma goodClass_periodic {q k H : ℕ} (_hk : 1 ≤ k) (a : ℕ) :
    GoodClass q k H (a + q ^ k) ↔ GoodClass q k H a := by
  unfold GoodClass
  constructor <;> intro h p hp m hm hdiv
  · apply h p hp m hm
    have hpk : p ^ k ∣ q ^ k := pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hp) k
    rw [show a + q ^ k + m = (a + m) + q ^ k by ring]
    exact dvd_add hdiv hpk
  · apply h p hp m hm
    have hpk : p ^ k ∣ q ^ k := pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hp) k
    rw [show a + q ^ k + m = (a + m) + q ^ k by ring] at hdiv
    exact (Nat.dvd_add_left hpk).mp hdiv

lemma tildeChi_eq_FMod_of_good {g : ℕ → ℂ} {q k H a m : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (t : ℝ) (hk : 1 ≤ k)
    (hgood : GoodClass q k H a) (hm : m ∈ Finset.Icc 1 (2 * H)) :
    tildeChi g χ t (a + m) = FMod g χ t (q ^ k) (a + m) := by
  have hq0 : q ≠ 0 := NeZero.ne q
  have hqk0 : q ^ k ≠ 0 := pow_ne_zero k hq0
  have hq_dvd : q ∣ q ^ k := dvd_pow_self q (by omega : k ≠ 0)
  have hMprimes : ∀ p : ℕ, p.Prime → p ∣ q ^ k → p ∣ q := fun p hp h => hp.dvd_of_dvd_pow h
  have ham1 : 1 ≤ a + m := by have := (Finset.mem_Icc.mp hm).1; omega
  symm
  refine FMod_eq_tildeChi χ t hq_dvd hqk0 hMprimes ham1 fun p hp => ?_
  have hndvd : ¬ p ^ k ∣ a + m := hgood p hp m hm
  have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpdvdq : p ∣ q := Nat.dvd_of_mem_primeFactors hp
  have hlt : (a + m).factorization p < k := by
    by_contra hge
    push_neg at hge
    exact hndvd ((hpprime.pow_dvd_iff_le_factorization (by omega)).mpr hge)
  have hdiv_eq : q ^ k / q = q ^ (k - 1) := by
    have h1 : q ^ k = q ^ (k - 1) * q := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    rw [h1, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hq0)]
  rw [hdiv_eq, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  have hqfac : 1 ≤ q.factorization p := hpprime.factorization_pos_of_dvd hq0 hpdvdq
  have hk1 : (a + m).factorization p ≤ k - 1 := by omega
  calc (a + m).factorization p ≤ k - 1 := hk1
    _ = (k - 1) * 1 := (mul_one _).symm
    _ ≤ (k - 1) * q.factorization p := Nat.mul_le_mul_left (k - 1) hqfac

/-- The averaged `H'`-sum at residue class `a`, set to `0` on bad classes. -/
def avgH (g : ℕ → ℂ) {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (k H a : ℕ) : ℝ :=
  if GoodClass q k H a then
    (1 / (H : ℝ)) * ∑ H' ∈ Finset.Icc (H + 1) (2 * H),
      ‖∑ m ∈ Finset.Icc 1 H', tildeChi g χ t (a + m)‖ ^ 2
  else 0

lemma avgH_nonneg (g : ℕ → ℂ) {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (k H a : ℕ) :
    0 ≤ avgH g χ t k H a := by
  unfold avgH
  split_ifs
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · exact le_rfl

lemma avgH_periodic (g : ℕ → ℂ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ)
    {k H : ℕ} (hk : 1 ≤ k) (a : ℕ) :
    avgH g χ t k H (a + q ^ k) = avgH g χ t k H a := by
  have hq_dvd : q ∣ q ^ k := dvd_pow_self q (by omega : k ≠ 0)
  unfold avgH
  by_cases hg : GoodClass q k H a
  · have hg' : GoodClass q k H (a + q ^ k) := (goodClass_periodic hk a).mpr hg
    rw [if_pos hg', if_pos hg]
    congr 1
    refine Finset.sum_congr rfl fun H' hH' => ?_
    congr 2
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm2 : m ∈ Finset.Icc 1 (2 * H) := Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hm).1, (Finset.mem_Icc.mp hm).2.trans (Finset.mem_Icc.mp hH').2⟩
    rw [tildeChi_eq_FMod_of_good χ t hk hg' hm2, tildeChi_eq_FMod_of_good χ t hk hg hm2,
      show a + q ^ k + m = (a + m) + q ^ k by ring, FMod_periodic g χ t hq_dvd]
  · have hg' : ¬ GoodClass q k H (a + q ^ k) := fun h => hg ((goodClass_periodic hk a).mp h)
    rw [if_neg hg', if_neg hg]

/-- Right-anchored differencing: if both `b` and `b + L` are `H`-good and `L ≤ 2 H₁ ≤ H / 2`,
then `‖∑_{m=1}^L χ̃(b+m)‖² ≤ 4 avgH(b) + 4 avgH(b + L)`. -/
lemma right_diff_bound (g : ℕ → ℂ) {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ)
    {k H H₁ b L : ℕ} (hH₁ : 1 ≤ H₁) (h4H₁ : 4 * H₁ ≤ H)
    (hL : L ∈ Finset.Icc (H₁ + 1) (2 * H₁))
    (hgb : GoodClass q k H b) (hgbL : GoodClass q k H (b + L)) :
    ‖∑ m ∈ Finset.Icc 1 L, tildeChi g χ t (b + m)‖ ^ 2 ≤
      4 * avgH g χ t k H b + 4 * avgH g χ t k H (b + L) := by
  have hL_le : L ≤ 2 * H₁ := (Finset.mem_Icc.mp hL).2
  have hL_pos : 1 ≤ L := by have := (Finset.mem_Icc.mp hL).1; omega
  set J : Finset ℕ := Finset.Icc (H + 1) (2 * H - 2 * H₁)
  have hJcard : J.card = H - 2 * H₁ := by
    rw [Nat.card_Icc]; omega
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hJpos : (0 : ℝ) < (J.card : ℝ) := by
    rw [hJcard]; exact_mod_cast (by omega : 0 < H - 2 * H₁)
  have hJhalf : (H : ℝ) / 2 ≤ (J.card : ℝ) := by
    rw [hJcard]
    have hnat : H ≤ 2 * (H - 2 * H₁) := by omega
    have hR : (H : ℝ) ≤ 2 * ((H - 2 * H₁ : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hstep : ∀ H' ∈ J,
      ‖∑ m ∈ Finset.Icc 1 L, tildeChi g χ t (b + m)‖ ^ 2 ≤
        2 * ‖∑ m ∈ Finset.Icc 1 (L + H'), tildeChi g χ t (b + m)‖ ^ 2 +
        2 * ‖∑ m ∈ Finset.Icc 1 H', tildeChi g χ t ((b + L) + m)‖ ^ 2 := by
    intro H' _
    have hsplit : ∑ m ∈ Finset.Icc 1 (L + H'), tildeChi g χ t (b + m) =
        (∑ m ∈ Finset.Icc 1 L, tildeChi g χ t (b + m)) +
        (∑ m ∈ Finset.Icc 1 H', tildeChi g χ t ((b + L) + m)) := by
      have hunion : Finset.Icc 1 (L + H') = Finset.Icc 1 L ∪ Finset.Icc (L + 1) (L + H') := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 L) (Finset.Icc (L + 1) (L + H')) := by
        rw [Finset.disjoint_left]; intro m h1 h2; rw [Finset.mem_Icc] at h1 h2; omega
      rw [hunion, Finset.sum_union hdisj]
      congr 1
      refine Finset.sum_bij (fun m _ => m - L) ?_ ?_ ?_ ?_
      · intro m hm; dsimp only; rw [Finset.mem_Icc] at hm ⊢; omega
      · intro m₁ hm₁ m₂ hm₂ heq; dsimp only at heq; rw [Finset.mem_Icc] at hm₁ hm₂; omega
      · intro r hr; rw [Finset.mem_Icc] at hr
        exact ⟨L + r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
      · intro m hm; dsimp only; rw [Finset.mem_Icc] at hm
        congr 1; omega
    have hdiff : ∑ m ∈ Finset.Icc 1 L, tildeChi g χ t (b + m) =
        (∑ m ∈ Finset.Icc 1 (L + H'), tildeChi g χ t (b + m)) -
        (∑ m ∈ Finset.Icc 1 H', tildeChi g χ t ((b + L) + m)) :=
      eq_sub_of_add_eq hsplit.symm
    rw [hdiff]
    exact norm_sq_sub_le _ _
  have hsum := Finset.sum_le_sum hstep
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hsub1 : ∑ H' ∈ J, ‖∑ m ∈ Finset.Icc 1 (L + H'), tildeChi g χ t (b + m)‖ ^ 2 ≤
      ∑ H'' ∈ Finset.Icc (H + 1) (2 * H), ‖∑ m ∈ Finset.Icc 1 H'', tildeChi g χ t (b + m)‖ ^ 2 := by
    have hinj : ∑ H' ∈ J, ‖∑ m ∈ Finset.Icc 1 (L + H'), tildeChi g χ t (b + m)‖ ^ 2 =
        ∑ H'' ∈ J.image (fun H' => L + H'), ‖∑ m ∈ Finset.Icc 1 H'', tildeChi g χ t (b + m)‖ ^ 2 := by
      rw [Finset.sum_image]
      intro x _ y _ hxy; omega
    rw [hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
    intro H'' hH''
    obtain ⟨H', hH'J, rfl⟩ := Finset.mem_image.mp hH''
    rw [Finset.mem_Icc] at hH'J ⊢
    omega
  have hsub2 : ∑ H' ∈ J, ‖∑ m ∈ Finset.Icc 1 H', tildeChi g χ t ((b + L) + m)‖ ^ 2 ≤
      ∑ H' ∈ Finset.Icc (H + 1) (2 * H), ‖∑ m ∈ Finset.Icc 1 H', tildeChi g χ t ((b + L) + m)‖ ^ 2 := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
    intro H' hH'
    rw [Finset.mem_Icc] at hH' ⊢
    omega
  have havg1 : ∑ H'' ∈ Finset.Icc (H + 1) (2 * H), ‖∑ m ∈ Finset.Icc 1 H'', tildeChi g χ t (b + m)‖ ^ 2 =
      (H : ℝ) * avgH g χ t k H b := by
    unfold avgH
    rw [if_pos hgb, ← mul_assoc, mul_one_div_cancel hHpos.ne', one_mul]
  have havg2 : ∑ H' ∈ Finset.Icc (H + 1) (2 * H), ‖∑ m ∈ Finset.Icc 1 H', tildeChi g χ t ((b + L) + m)‖ ^ 2 =
      (H : ℝ) * avgH g χ t k H (b + L) := by
    unfold avgH
    rw [if_pos hgbL, ← mul_assoc, mul_one_div_cancel hHpos.ne', one_mul]
  have hcomb : (J.card : ℝ) * ‖∑ m ∈ Finset.Icc 1 L, tildeChi g χ t (b + m)‖ ^ 2 ≤
      2 * (H : ℝ) * avgH g χ t k H b + 2 * (H : ℝ) * avgH g χ t k H (b + L) := by
    calc (J.card : ℝ) * ‖∑ m ∈ Finset.Icc 1 L, tildeChi g χ t (b + m)‖ ^ 2
        ≤ 2 * ∑ H' ∈ J, ‖∑ m ∈ Finset.Icc 1 (L + H'), tildeChi g χ t (b + m)‖ ^ 2 +
          2 * ∑ H' ∈ J, ‖∑ m ∈ Finset.Icc 1 H', tildeChi g χ t ((b + L) + m)‖ ^ 2 := hsum
      _ ≤ 2 * ((H : ℝ) * avgH g χ t k H b) + 2 * ((H : ℝ) * avgH g χ t k H (b + L)) := by
          rw [← havg1, ← havg2]
          exact add_le_add (mul_le_mul_of_nonneg_left hsub1 (by norm_num))
            (mul_le_mul_of_nonneg_left hsub2 (by norm_num))
      _ = 2 * (H : ℝ) * avgH g χ t k H b + 2 * (H : ℝ) * avgH g χ t k H (b + L) := by ring
  have hlow : ((H : ℝ) / 2) * ‖∑ m ∈ Finset.Icc 1 L, tildeChi g χ t (b + m)‖ ^ 2 ≤
      (J.card : ℝ) * ‖∑ m ∈ Finset.Icc 1 L, tildeChi g χ t (b + m)‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hJhalf (sq_nonneg _)
  nlinarith

/-! ### Uniformity of the quarter-interval `S₁` modulo `M = 2^{k-2} q_odd^k` (for `2 ∣ q`) -/

lemma sum_quarter_interval_eq {v k q_odd : ℕ} (hv : 1 ≤ v) (hk : 2 ≤ k) (hqodd : 1 ≤ q_odd)
    (hcop2 : Nat.Coprime 2 q_odd) (Φ : ℕ → ℝ)
    (hΦ : ∀ n, Φ (n + 2 ^ (k - 2) * q_odd ^ k) = Φ n) :
    ∑ b ∈ (Finset.Icc 1 ((2 ^ v * q_odd) ^ k)).filter
        (fun b => 1 ≤ b % 2 ^ k ∧ b % 2 ^ k ≤ 2 ^ (k - 2)), Φ b =
      ((2 ^ (k * v - k) : ℕ) : ℝ) *
        ∑ r ∈ Finset.Icc 1 (2 ^ (k - 2) * q_odd ^ k), Φ r := by
  set A : ℕ := 2 ^ (k * v)
  set B : ℕ := q_odd ^ k
  set A' : ℕ := 2 ^ (k - 2)
  set M : ℕ := A' * B
  have hqk_eq : (2 ^ v * q_odd) ^ k = A * B := by
    rw [mul_pow, ← pow_mul, mul_comm v k]
  have hApos : 0 < A := by positivity
  have hBpos : 0 < B := by positivity
  have hA'pos : 0 < A' := by positivity
  have hMpos : 0 < M := Nat.mul_pos hA'pos hBpos
  haveI : NeZero A := ⟨hApos.ne'⟩
  haveI : NeZero B := ⟨hBpos.ne'⟩
  haveI : NeZero A' := ⟨hA'pos.ne'⟩
  haveI : NeZero M := ⟨hMpos.ne'⟩
  haveI : NeZero (A * B) := ⟨(Nat.mul_pos hApos hBpos).ne'⟩
  have hcopAB : Nat.Coprime A B := (hcop2.pow_left (k * v)).pow_right k
  have hcopA'B : Nat.Coprime A' B := (hcop2.pow_left (k - 2)).pow_right k
  have h2k_dvd_A : 2 ^ k ∣ A := Nat.pow_dvd_pow 2 (Nat.le_mul_of_pos_right k (by omega))
  have hA'_dvd_A : A' ∣ A := Nat.pow_dvd_pow 2 ((Nat.sub_le k 2).trans (Nat.le_mul_of_pos_right k (by omega)))
  have hM_dvd_AB : M ∣ A * B := Nat.mul_dvd_mul_right hA'_dvd_A B
  -- Define `Φ` on `ZMod M`
  let Ψ : ZMod M → ℝ := fun x => Φ x.val
  have hΦΨ : ∀ n : ℕ, Φ n = Ψ (n : ZMod M) := fun n => by
    dsimp only [Ψ]; rw [ZMod.val_natCast, periodic_mod Φ hΦ]
  let eM := ZMod.chineseRemainder hcopA'B
  let eAB := ZMod.chineseRemainder hcopAB
  -- Rewrite LHS as sum over `x : ZMod (A * B)`
  rw [hqk_eq, Finset.sum_filter]
  have hcond_eq : ∀ b ∈ Finset.Icc 1 (A * B),
      (if 1 ≤ b % 2 ^ k ∧ b % 2 ^ k ≤ A' then Φ b else 0) =
      (if 1 ≤ (b : ZMod (A * B)).val % 2 ^ k ∧ (b : ZMod (A * B)).val % 2 ^ k ≤ A' then
        Ψ (ZMod.castHom hM_dvd_AB (ZMod M) (b : ZMod (A * B))) else 0) := by
    intro b hb
    have hcast : ZMod.castHom hM_dvd_AB (ZMod M) (b : ZMod (A * B)) = (b : ZMod M) := by
      simp [map_natCast]
    rw [hcast, ← hΦΨ b]
    have hvalmod : (b : ZMod (A * B)).val % 2 ^ k = b % 2 ^ k := by
      rw [ZMod.val_natCast]
      exact Nat.mod_mod_of_dvd b (h2k_dvd_A.trans (dvd_mul_right A B))
    rw [hvalmod]
  rw [Finset.sum_congr rfl hcond_eq,
    sum_Icc_eq_sum_zmod (fun x : ZMod (A * B) =>
      if 1 ≤ x.val % 2 ^ k ∧ x.val % 2 ^ k ≤ A' then Ψ (ZMod.castHom hM_dvd_AB (ZMod M) x) else 0)]
  -- Transport via `eAB : ZMod (A * B) ≃+* ZMod A × ZMod B`
  rw [← Equiv.sum_comp eAB.symm.toEquiv]
  simp only [RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe]
  -- Simplify `(eAB.symm (y, z)).val % 2^k` and `ZMod.castHom hM_dvd_AB (eAB.symm (y, z))`
  have hprod_term : ∀ p : ZMod A × ZMod B,
      (if 1 ≤ (eAB.symm p).val % 2 ^ k ∧ (eAB.symm p).val % 2 ^ k ≤ A' then
        Ψ (ZMod.castHom hM_dvd_AB (ZMod M) (eAB.symm p)) else 0) =
      (if 1 ≤ p.1.val % 2 ^ k ∧ p.1.val % 2 ^ k ≤ A' then
        Ψ (eM.symm (ZMod.castHom hA'_dvd_A (ZMod A') p.1, p.2)) else 0) := by
    intro ⟨y, z⟩
    dsimp only
    have hy : ZMod.castHom (dvd_mul_right A B) (ZMod A) (eAB.symm (y, z)) = y := by
      have h := congrArg Prod.fst (eAB.apply_symm_apply (y, z))
      simpa [eAB, ZMod.chineseRemainder] using h
    have hz : ZMod.castHom (dvd_mul_left B A) (ZMod B) (eAB.symm (y, z)) = z := by
      have h := congrArg Prod.snd (eAB.apply_symm_apply (y, z))
      simpa [eAB, ZMod.chineseRemainder] using h
    have hvaly : (eAB.symm (y, z)).val % 2 ^ k = y.val % 2 ^ k := by
      have h1 : ((eAB.symm (y, z)).val : ZMod A) = y := by
        rw [← ZMod.natCast_zmod_val (eAB.symm (y, z)), map_natCast] at hy
        exact hy
      have h2 : (eAB.symm (y, z)).val % A = y.val % A := by
        have := congrArg ZMod.val h1
        rw [ZMod.val_natCast, ← Nat.mod_eq_of_lt (ZMod.val_lt y)] at this
        exact this
      calc (eAB.symm (y, z)).val % 2 ^ k = ((eAB.symm (y, z)).val % A) % 2 ^ k :=
            (Nat.mod_mod_of_dvd _ h2k_dvd_A).symm
        _ = (y.val % A) % 2 ^ k := by rw [h2]
        _ = y.val % 2 ^ k := Nat.mod_mod_of_dvd _ h2k_dvd_A
    have hM_eq : ZMod.castHom hM_dvd_AB (ZMod M) (eAB.symm (y, z)) =
        eM.symm (ZMod.castHom hA'_dvd_A (ZMod A') y, z) := by
      set w := eAB.symm (y, z)
      have hw : w = (w.val : ZMod (A * B)) := (ZMod.natCast_zmod_val w).symm
      have hy' : (w.val : ZMod A) = y := by
        rw [← map_natCast (ZMod.castHom (dvd_mul_right A B) (ZMod A)), ← hw]; exact hy
      have hz' : (w.val : ZMod B) = z := by
        rw [← map_natCast (ZMod.castHom (dvd_mul_left B A) (ZMod B)), ← hw]; exact hz
      apply eM.injective
      rw [eM.apply_symm_apply, hw, map_natCast, map_natCast, ← hy', map_natCast, ← hz']
      ext <;> simp
    rw [hvaly, hM_eq]
  simp_rw [hprod_term]
  rw [Fintype.sum_prod_type]
  -- Rewrite RHS similarly via `eM`
  have hrhs : ∑ r ∈ Finset.Icc 1 M, Φ r =
      ∑ u : ZMod A', ∑ z : ZMod B, Ψ (eM.symm (u, z)) := by
    simp_rw [hΦΨ]
    rw [sum_Icc_eq_sum_zmod Ψ, ← Equiv.sum_comp eM.symm.toEquiv, Fintype.sum_prod_type]
    simp only [RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe]
  rw [hrhs, Finset.mul_sum]
  -- Now compare the `y : ZMod A` sum with `2^(k*v - k)` times the `u : ZMod A'` sum
  let F : ZMod A' → ℝ := fun u => ∑ z : ZMod B, Ψ (eM.symm (u, z))
  have hlhs_simp : ∑ y : ZMod A, ∑ z : ZMod B,
        (if 1 ≤ y.val % 2 ^ k ∧ y.val % 2 ^ k ≤ A' then
          Ψ (eM.symm (ZMod.castHom hA'_dvd_A (ZMod A') y, z)) else 0) =
      ∑ y ∈ Finset.univ.filter (fun y : ZMod A => 1 ≤ y.val % 2 ^ k ∧ y.val % 2 ^ k ≤ A'),
        F (ZMod.castHom hA'_dvd_A (ZMod A') y) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> simp [F]
  rw [hlhs_simp]
  -- Bijection between `(r₀, j) ∈ Icc 1 A' ×ˢ range (2^(k*v - k))` and the filtered `y : ZMod A`
  have hbij : ∑ y ∈ Finset.univ.filter (fun y : ZMod A => 1 ≤ y.val % 2 ^ k ∧ y.val % 2 ^ k ≤ A'),
        F (ZMod.castHom hA'_dvd_A (ZMod A') y) =
      ∑ p ∈ Finset.Icc 1 A' ×ˢ Finset.range (2 ^ (k * v - k)), F (p.1 : ZMod A') := by
    symm
    have hpow_mul : 2 ^ k * 2 ^ (k * v - k) = A := by
      rw [← pow_add, Nat.add_sub_of_le (by nlinarith : k ≤ k * v)]
    have hA'_lt_2k : A' < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have hA'_dvd_2k : A' ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
    refine Finset.sum_bij (fun p _ => ((p.1 + p.2 * 2 ^ k : ℕ) : ZMod A)) ?_ ?_ ?_ ?_
    · intro ⟨r₀, j⟩ hp
      rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hp
      have hltA : r₀ + j * 2 ^ k < A := by
        calc r₀ + j * 2 ^ k < 2 ^ k + j * 2 ^ k := by omega
          _ = (j + 1) * 2 ^ k := by ring
          _ ≤ 2 ^ (k * v - k) * 2 ^ k := Nat.mul_le_mul_right _ hp.2
          _ = A := by rw [mul_comm, hpow_mul]
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hval : ((r₀ + j * 2 ^ k : ℕ) : ZMod A).val = r₀ + j * 2 ^ k := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hltA]
      rw [hval, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (lt_of_le_of_lt hp.1.2 hA'_lt_2k)]
      exact hp.1
    · intro ⟨r₁, j₁⟩ hp₁ ⟨r₂, j₂⟩ hp₂ heq
      rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hp₁ hp₂
      have hlt₁ : r₁ + j₁ * 2 ^ k < A := by
        calc r₁ + j₁ * 2 ^ k < 2 ^ k + j₁ * 2 ^ k := by omega
          _ = (j₁ + 1) * 2 ^ k := by ring
          _ ≤ 2 ^ (k * v - k) * 2 ^ k := Nat.mul_le_mul_right _ hp₁.2
          _ = A := by rw [mul_comm, hpow_mul]
      have hlt₂ : r₂ + j₂ * 2 ^ k < A := by
        calc r₂ + j₂ * 2 ^ k < 2 ^ k + j₂ * 2 ^ k := by omega
          _ = (j₂ + 1) * 2 ^ k := by ring
          _ ≤ 2 ^ (k * v - k) * 2 ^ k := Nat.mul_le_mul_right _ hp₂.2
          _ = A := by rw [mul_comm, hpow_mul]
      have hval := congrArg ZMod.val heq
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hval
      have hr : r₁ = r₂ := by
        have hmod := congrArg (· % 2 ^ k) hval
        dsimp only at hmod
        rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt (lt_of_le_of_lt hp₁.1.2 hA'_lt_2k),
          Nat.mod_eq_of_lt (lt_of_le_of_lt hp₂.1.2 hA'_lt_2k)] at hmod
        exact hmod
      have hj : j₁ = j₂ := by
        have hdiv := congrArg (· / 2 ^ k) hval
        dsimp only at hdiv
        rw [Nat.add_mul_div_right _ _ (by positivity : 0 < 2 ^ k),
          Nat.add_mul_div_right _ _ (by positivity : 0 < 2 ^ k),
          Nat.div_eq_of_lt (lt_of_le_of_lt hp₁.1.2 hA'_lt_2k),
          Nat.div_eq_of_lt (lt_of_le_of_lt hp₂.1.2 hA'_lt_2k), zero_add, zero_add] at hdiv
        exact hdiv
      exact Prod.ext hr hj
    · intro y hy
      rw [Finset.mem_filter] at hy
      refine ⟨(y.val % 2 ^ k, y.val / 2 ^ k), ?_, ?_⟩
      · rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
        refine ⟨hy.2, ?_⟩
        rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ k), mul_comm, hpow_mul]
        exact ZMod.val_lt y
      · dsimp only
        rw [mul_comm (y.val / 2 ^ k) (2 ^ k), Nat.mod_add_div, ZMod.natCast_zmod_val]
    · intro ⟨r₀, j⟩ _
      dsimp only
      congr 1
      rw [map_natCast, Nat.cast_add, Nat.cast_mul]
      have h2k0 : ((2 ^ k : ℕ) : ZMod A') = 0 :=
        (ZMod.natCast_zmod_eq_zero_iff_dvd (2 ^ k) A').mpr hA'_dvd_2k
      rw [h2k0, mul_zero, add_zero]
  rw [hbij, Finset.sum_product]
  simp_rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [← Finset.mul_sum, sum_Icc_eq_sum_zmod F, Finset.mul_sum]

/-! ### Unified `H → H₁` reduction to full `M`-periodic `FMod` average -/

set_option maxHeartbeats 1200000 in
/-- From `(4.6)` at scale `(H, k)` (with `2 H q ≤ 2^k` and `4 H ≤ q^k`), we obtain a modulus `M`
with `q ∣ M`, `M ∣ q^k`, `M ≥ H q / 2`, and `q^{i+1} ∣ M` for all `i` with `q^{i+1} ≤ H₁ * q`,
such that the FULL average of `‖∑_{m=1}^L FMod g χ t M (a+m)‖²` over `a ∈ [1, M]` and
`L ∈ [H₁+1, 2H₁]` is bounded by `32 * K' + 2`. -/
theorem reduction_to_full_FMod {g : ℕ → ℂ} (hgunit : ∀ n : ℕ, 1 ≤ n → ‖g n‖ = 1)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive) (t : ℝ)
    {K' : ℝ} (hK' : 0 ≤ K') {H k : ℕ} (hk : 1 ≤ k)
    (hH1 : 48 ≤ Nat.sqrt (Nat.sqrt (Nat.sqrt H)))
    (h2 : 2 * (H : ℝ) * (q : ℝ) ≤ (2 ^ k : ℝ))
    (h4 : 4 * (H : ℝ) ≤ ((q ^ k : ℕ) : ℝ))
    (hbound : (1 / ((q ^ k : ℕ) : ℝ)) *
        ∑ a ∈ (Finset.Icc 1 (q ^ k)).filter (fun a => GoodClass q k H a),
          (1 / (H : ℝ)) * ∑ H' ∈ Finset.Icc (H + 1) (2 * H),
            ‖∑ m ∈ Finset.Icc 1 H', tildeChi g χ t (a + m)‖ ^ 2 ≤ K') :
    let H₁ := Nat.sqrt (Nat.sqrt (Nat.sqrt H))
    ∃ M : ℕ, q ∣ M ∧ M ∣ q ^ k ∧ M ≠ 0 ∧
      (∀ i : ℕ, q ^ (i + 1) ≤ H₁ * q → q ^ (i + 1) ∣ M) ∧
      (1 / (M : ℝ)) * ∑ a ∈ Finset.Icc 1 M,
        (1 / (H₁ : ℝ)) * ∑ L ∈ Finset.Icc (H₁ + 1) (2 * H₁),
          ‖∑ m ∈ Finset.Icc 1 L, FMod g χ t M (a + m)‖ ^ 2 ≤ 32 * K' + 2 := by
  intro H₁
  have hH₁_pow : H₁ ^ 8 ≤ H := iter_sqrt_pow_eight_le H
  have hH₁_pos : 1 ≤ H₁ := by omega
  have h4H₁ : 4 * H₁ ≤ H := by
    have : 4 * H₁ ≤ H₁ ^ 8 := by nlinarith [pow_le_pow_left₀ (by omega : 0 ≤ 48) hH1 7]
    omega
  have h2H_nat : 2 * H * q ≤ 2 ^ k := by exact_mod_cast h2
  have h4H_nat : 4 * H ≤ q ^ k := by exact_mod_cast h4
  have hq2 : 2 ≤ q := by
    by_contra hlt
    have hq1 : q = 1 := by have := NeZero.ne q; omega
    rw [hq1, one_pow] at h4H_nat
    omega
  have hq3 : 3 ≤ q := three_le_of_primitive hprim hq2
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hk1 : k = 1 := by omega
    rw [hk1] at h2H_nat
    nlinarith
  have hqk0 : q ^ k ≠ 0 := pow_ne_zero k (NeZero.ne q)
  have hqk_pos : (0 : ℝ) < ((q ^ k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hqk0)
  have hH₁_Rpos : (0 : ℝ) < (H₁ : ℝ) := by exact_mod_cast hH₁_pos
  -- Rewrite `hbound` in terms of `avgH`
  have havg_bound : ∑ a ∈ Finset.Icc 1 (q ^ k), avgH g χ t k H a ≤ K' * ((q ^ k : ℕ) : ℝ) := by
    have hsum_eq : ∑ a ∈ Finset.Icc 1 (q ^ k), avgH g χ t k H a =
        ∑ a ∈ (Finset.Icc 1 (q ^ k)).filter (fun a => GoodClass q k H a),
          (1 / (H : ℝ)) * ∑ H' ∈ Finset.Icc (H + 1) (2 * H),
            ‖∑ m ∈ Finset.Icc 1 H', tildeChi g χ t (a + m)‖ ^ 2 := by
      rw [Finset.sum_filter]; rfl
    rw [hsum_eq]
    rwa [one_div_mul_eq_div, div_le_iff₀ hqk_pos] at hbound
  -- Odd-prime bad-count bound: `48 * q * H * H₁^2 ≤ 3^k`
  have h3k_bound : 48 * q * H * H₁ ^ 2 ≤ 3 ^ k := by
    have hsq : (48 * q * H * H₁ ^ 2) ^ 2 ≤ (3 ^ k) ^ 2 := by
      have h1 : 48 ^ 2 * H₁ ^ 4 ≤ 8 * H := by
        have h48 : 48 ^ 2 ≤ H₁ ^ 2 := Nat.pow_le_pow_left hH1 2
        have h6 : 48 ^ 2 * H₁ ^ 4 ≤ H₁ ^ 6 := by
          calc 48 ^ 2 * H₁ ^ 4 ≤ H₁ ^ 2 * H₁ ^ 4 := Nat.mul_le_mul_right _ h48
            _ = H₁ ^ 6 := by ring
        have h68 : H₁ ^ 6 ≤ H₁ ^ 8 := Nat.pow_le_pow_right hH₁_pos (by omega)
        omega
      calc (48 * q * H * H₁ ^ 2) ^ 2
          = (48 ^ 2 * H₁ ^ 4) * (q ^ 2 * H ^ 2) := by ring
        _ ≤ (8 * H) * (q ^ 2 * H ^ 2) := Nat.mul_le_mul_right _ h1
        _ = 8 * H ^ 3 * q ^ 2 := by ring
        _ ≤ 8 * H ^ 3 * q ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
        _ = (2 * H * q) ^ 3 := by ring
        _ ≤ (2 ^ k) ^ 3 := Nat.pow_le_pow_left h2H_nat 3
        _ ≤ (3 ^ k) ^ 2 := pow_two_cube_le_pow_three_sq k
    exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (Nat.zero_le _) hsq
  -- General odd-prime bad-count inside `Icc 1 (q^k)`
  have hodd_bad_card :
      ((Finset.Icc 1 (q ^ k)).filter (fun b =>
        ∃ p ∈ q.primeFactors, p ≠ 2 ∧ ∃ m ∈ Finset.Icc 1 (2 * H + 2 * H₁), p ^ k ∣ b + m)).card
      ≤ q * (3 * H) * (q ^ k / 3 ^ k) := by
    have hsub : (Finset.Icc 1 (q ^ k)).filter (fun b =>
        ∃ p ∈ q.primeFactors, p ≠ 2 ∧ ∃ m ∈ Finset.Icc 1 (2 * H + 2 * H₁), p ^ k ∣ b + m) ⊆
      (q.primeFactors.filter (fun p => p ≠ 2)).biUnion (fun p =>
        (Finset.Icc 1 (2 * H + 2 * H₁)).biUnion (fun m =>
          (Finset.Icc 1 (q ^ k)).filter (fun b => p ^ k ∣ b + m))) := by
      intro b hb
      rw [Finset.mem_filter] at hb
      obtain ⟨hbI, p, hp, hp2, m, hm, hdvd⟩ := hb
      rw [Finset.mem_biUnion]
      refine ⟨p, Finset.mem_filter.mpr ⟨hp, hp2⟩, Finset.mem_biUnion.mpr ⟨m, hm, ?_⟩⟩
      exact Finset.mem_filter.mpr ⟨hbI, hdvd⟩
    refine (Finset.card_le_card hsub).trans ?_
    refine (Finset.card_biUnion_le).trans ?_
    have hterm : ∀ p ∈ q.primeFactors.filter (fun p => p ≠ 2),
        ((Finset.Icc 1 (2 * H + 2 * H₁)).biUnion (fun m =>
          (Finset.Icc 1 (q ^ k)).filter (fun b => p ^ k ∣ b + m))).card ≤
        (3 * H) * (q ^ k / 3 ^ k) := by
      intro p hp
      rw [Finset.mem_filter] at hp
      have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp.1
      have hp3 : 3 ≤ p := by have := hpprime.two_le; omega
      have hpk_dvd : p ^ k ∣ q ^ k := pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hp.1) k
      refine (Finset.card_biUnion_le).trans ?_
      have hinner : ∀ m ∈ Finset.Icc 1 (2 * H + 2 * H₁),
          ((Finset.Icc 1 (q ^ k)).filter (fun b => p ^ k ∣ b + m)).card ≤ q ^ k / 3 ^ k := by
        intro m _
        rw [card_Icc_dvd_shift (Nat.one_le_pow k p hpprime.pos) hpk_dvd m]
        exact Nat.div_le_div_left (Nat.pow_le_pow_left hp3 k) (by positivity)
      refine (Finset.sum_le_sum hinner).trans ?_
      rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, smul_eq_mul]
    have hpf_card : (q.primeFactors.filter (fun p => p ≠ 2)).card ≤ q := by
      refine (Finset.card_filter_le _ _).trans ?_
      have hsubq : q.primeFactors ⊆ Finset.Icc 1 q := fun p hp =>
        Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).one_le,
          Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)⟩
      exact (Finset.card_le_card hsubq).trans (by rw [Nat.card_Icc]; omega)
    simpa [mul_assoc] using Nat.mul_le_mul_right (3 * H * (q ^ k / 3 ^ k)) hpf_card
  -- Bound `Φ(b) ≤ 4 * H₁^2` for any `M` with `q ∣ M`, `M ∣ q^k`
  have hPhi_le : ∀ (M : ℕ) (hqM : q ∣ M) (hMqk : M ∣ q ^ k) (b : ℕ),
      (1 / (H₁ : ℝ)) * ∑ L ∈ Finset.Icc (H₁ + 1) (2 * H₁),
        ‖∑ m ∈ Finset.Icc 1 L, FMod g χ t M (b + m)‖ ^ 2 ≤ 4 * (H₁ : ℝ) ^ 2 := by
    intro M hqM hMqk b
    have hMprimes : ∀ p : ℕ, p.Prime → p ∣ M → p ∣ q := fun p hp h =>
      hp.dvd_of_dvd_pow (h.trans hMqk)
    have hLcard : ((Finset.Icc (H₁ + 1) (2 * H₁)).card : ℝ) = (H₁ : ℝ) := by
      rw [Nat.card_Icc]; exact_mod_cast (by omega : 2 * H₁ + 1 - (H₁ + 1) = H₁)
    have hterm : ∀ L ∈ Finset.Icc (H₁ + 1) (2 * H₁),
        ‖∑ m ∈ Finset.Icc 1 L, FMod g χ t M (b + m)‖ ^ 2 ≤ 4 * (H₁ : ℝ) ^ 2 := by
      intro L hL
      have hL2 : (L : ℝ) ≤ 2 * (H₁ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hL).2
      have hnorm : ‖∑ m ∈ Finset.Icc 1 L, FMod g χ t M (b + m)‖ ≤ (L : ℝ) := by
        calc ‖∑ m ∈ Finset.Icc 1 L, FMod g χ t M (b + m)‖
            ≤ ∑ m ∈ Finset.Icc 1 L, ‖FMod g χ t M (b + m)‖ := norm_sum_le _ _
          _ ≤ ∑ _m ∈ Finset.Icc 1 L, (1 : ℝ) := Finset.sum_le_sum fun m hm =>
              norm_FMod_le_one hgunit χ t hqM hMprimes (by have := (Finset.mem_Icc.mp hm).1; omega)
          _ = (L : ℝ) := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]; exact_mod_cast (by omega : L + 1 - 1 = L)
      have hnorm2 : ‖∑ m ∈ Finset.Icc 1 L, FMod g χ t M (b + m)‖ ≤ 2 * (H₁ : ℝ) := hnorm.trans hL2
      calc ‖∑ m ∈ Finset.Icc 1 L, FMod g χ t M (b + m)‖ ^ 2
          ≤ (2 * (H₁ : ℝ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm2 2
        _ = 4 * (H₁ : ℝ) ^ 2 := by ring
    calc (1 / (H₁ : ℝ)) * ∑ L ∈ Finset.Icc (H₁ + 1) (2 * H₁),
            ‖∑ m ∈ Finset.Icc 1 L, FMod g χ t M (b + m)‖ ^ 2
        ≤ (1 / (H₁ : ℝ)) * ∑ _L ∈ Finset.Icc (H₁ + 1) (2 * H₁), (4 * (H₁ : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
      _ = 4 * (H₁ : ℝ) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, hLcard, ← mul_assoc, one_div_mul_cancel hH₁_Rpos.ne', one_mul]
  -- Shared bound for summing `right_diff_bound` over any subset of `Icc 1 (q^k)`
  have hsum_diff_sub : ∀ (T : Finset ℕ), T ⊆ Finset.Icc 1 (q ^ k) →
      ∑ b ∈ T, (1 / (H₁ : ℝ)) * ∑ L ∈ Finset.Icc (H₁ + 1) (2 * H₁),
        (4 * avgH g χ t k H b + 4 * avgH g χ t k H (b + L)) ≤ 8 * K' * ((q ^ k : ℕ) : ℝ) := by
    intro T hT
    calc ∑ b ∈ T, (1 / (H₁ : ℝ)) * ∑ L ∈ Finset.Icc (H₁ + 1) (2 * H₁),
            (4 * avgH g χ t k H b + 4 * avgH g χ t k H (b + L))
        ≤ ∑ b ∈ Finset.Icc 1 (q ^ k), (1 / (H₁ : ℝ)) * ∑ L ∈ Finset.Icc (H₁ + 1) (2 * H₁),
            (4 * avgH g χ t k H b + 4 * avgH g χ t k H (b + L)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hT
            (fun _ _ _ => mul_nonneg (by positivity)
              (Finset.sum_nonneg fun _ _ => add_nonneg
                (mul_nonneg (by norm_num) (avgH_nonneg g χ t k H _))
                (mul_nonneg (by norm_num) (avgH_nonneg g χ t k H _))))
      _ = (1 / (H₁ : ℝ)) * ∑ L ∈ Finset.Icc (H₁ + 1) (2 * H₁),
            (4 * ∑ b ∈ Finset.Icc 1 (q ^ k), avgH g χ t k H b +
             4 * ∑ b ∈ Finset.Icc 1 (q ^ k), avgH g χ t k H (b + L)) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun L _ => ?_
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = (1 / (H₁ : ℝ)) * ∑ _L ∈ Finset.Icc (H₁ + 1) (2 * H₁),
            (8 * ∑ b ∈ Finset.Icc 1 (q ^ k), avgH g χ t k H b) := by
          congr 1
          refine Finset.sum_congr rfl fun L _ => ?_
          rw [sum_Icc_shift_periodic (Nat.pos_of_ne_zero hqk0) (avgH g χ t k H)
            (avgH_periodic g χ t hk) L]
          ring
      _ = 8 * ∑ b ∈ Finset.Icc 1 (q ^ k), avgH g χ t k H b := by
          have hLcard : ((Finset.Icc (H₁ + 1) (2 * H₁)).card : ℝ) = (H₁ : ℝ) := by
            rw [Nat.card_Icc]; exact_mod_cast (by omega : 2 * H₁ + 1 - (H₁ + 1) = H₁)
          rw [Finset.sum_const, nsmul_eq_mul, hLcard, ← mul_assoc,
            one_div_mul_cancel hH₁_Rpos.ne', one_mul]
      _ ≤ 8 * (K' * ((q ^ k : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left havg_bound (by norm_num)
      _ = 8 * K' * ((q ^ k : ℕ) : ℝ) := by ring
  -- Split into `2 ∤ q` and `2 ∣ q`
  by_cases h2q : 2 ∣ q
  · -- Even `q`: `q = 2^v * q_odd`, `M = 2^{k-2} * q_odd^k`
    set v : ℕ := q.factorization 2
    have hv : 1 ≤ v := Nat.Prime.factorization_pos_of_dvd Nat.prime_two (NeZero.ne q) h2q
    have h2v_dvd : 2 ^ v ∣ q := Nat.ordProj_dvd q 2
    set q_odd : ℕ := q / 2 ^ v
    have hq_eq : q = 2 ^ v * q_odd := (Nat.mul_div_cancel' h2v_dvd).symm
    have hqodd_pos : 1 ≤ q_odd := Nat.div_pos (Nat.le_of_dvd (by omega) h2v_dvd) (by positivity)
    have h2_ndvd_qodd : ¬ 2 ∣ q_odd := Nat.not_dvd_ordCompl Nat.prime_two (NeZero.ne q)
    have hcop2 : Nat.Coprime 2 q_odd := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2_ndvd_qodd
    have h2v_le_q : 2 ^ v ≤ q := Nat.le_of_dvd (by omega) h2v_dvd
    have hkv3 : v + 3 ≤ k := by
      have hpow : 2 ^ (v + 3) ≤ 2 ^ k := by
        calc 2 ^ (v + 3) = 8 * 2 ^ v := by rw [pow_add]; norm_num; ring
          _ ≤ 2 * H * q := by nlinarith
          _ ≤ 2 ^ k := h2H_nat
      exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow
    set M : ℕ := 2 ^ (k - 2) * q_odd ^ k
    have hM0 : M ≠ 0 := mul_ne_zero (by positivity) (pow_ne_zero k (by omega))
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM0)
    have hqM : q ∣ M := by
      rw [hq_eq]
      exact Nat.mul_dvd_mul (Nat.pow_dvd_pow 2 (by omega)) (dvd_pow_self q_odd (by omega))
    have hMqk : M ∣ q ^ k := by
      rw [hq_eq, mul_pow, ← pow_mul]
      exact Nat.mul_dvd_mul_right
        (Nat.pow_dvd_pow 2 ((Nat.sub_le k 2).trans (Nat.le_mul_of_pos_left k (by omega)))) _
    have hMprimes : ∀ p : ℕ, p.Prime → p ∣ M → p ∣ q := fun p hp h =>
      hp.dvd_of_dvd_pow (h.trans hMqk)
    have hqi_dvd : ∀ i : ℕ, q ^ (i + 1) ≤ H₁ * q → q ^ (i + 1) ∣ M := by
      intro i hi
      rw [hq_eq, mul_pow, ← pow_mul]
      refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 2 ?_) (Nat.pow_dvd_pow q_odd ?_)
      · have h2pow : 2 ^ (v * (i + 1)) ≤ 2 ^ (k - 2) := by
          have h1 : 2 ^ (v * (i + 1)) ≤ q ^ (i + 1) := by
            rw [pow_mul]; exact Nat.pow_le_pow_left h2v_le_q (i + 1)
          have h2 : 4 * (H₁ * q) ≤ 2 ^ k := by
            have : 4 * H₁ ≤ 2 * H := by omega
            calc 4 * (H₁ * q) = (4 * H₁) * q := by ring
              _ ≤ (2 * H) * q := Nat.mul_le_mul_right q this
              _ ≤ 2 ^ k := h2H_nat
          have h3 : 4 * 2 ^ (k - 2) = 2 ^ k := by
            calc 4 * 2 ^ (k - 2) = 2 ^ 2 * 2 ^ (k - 2) := by norm_num
              _ = 2 ^ (2 + (k - 2)) := (pow_add 2 2 (k - 2)).symm
              _ = 2 ^ k := by congr 1; omega
          omega
        exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h2pow
      · have hpow : q ^ (i + 1) ≤ q ^ k := by
          calc q ^ (i + 1) ≤ H₁ * q := hi
            _ ≤ 2 * H * q := by nlinarith
            _ ≤ 2 ^ k := h2H_nat
            _ ≤ q ^ k := Nat.pow_le_pow_left (by omega) k
        exact (Nat.pow_le_pow_iff_right (by omega : 1 < q)).mp hpow
    refine ⟨M, hqM, hMqk, hM0, hqi_dvd, ?_⟩
    -- Define `Φ(b)` and apply `sum_quarter_interval_eq`
    let Φ : ℕ → ℝ := fun b =>
      (1 / (H₁ : ℝ)) * ∑ L ∈ Finset.Icc (H₁ + 1) (2 * H₁),
        ‖∑ m ∈ Finset.Icc 1 L, FMod g χ t M (b + m)‖ ^ 2
    have hΦ_per : ∀ n, Φ (n + M) = Φ n := fun n => by
      dsimp only [Φ]
      congr 1
      refine Finset.sum_congr rfl fun L _ => ?_
      congr 2
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [show n + M + m = (n + m) + M by ring, FMod_periodic g χ t hqM]
    set S₁ : Finset ℕ := (Finset.Icc 1 (q ^ k)).filter
      (fun b => 1 ≤ b % 2 ^ k ∧ b % 2 ^ k ≤ 2 ^ (k - 2))
    have hS₁_eq : ∑ b ∈ S₁, Φ b = ((2 ^ (k * v - k) : ℕ) : ℝ) * ∑ r ∈ Finset.Icc 1 M, Φ r := by
      have h := sum_quarter_interval_eq hv hk2 hqodd_pos hcop2 Φ hΦ_per
      simpa [S₁, M, ← hq_eq] using h
    have hqk_M : ((q ^ k : ℕ) : ℝ) = 4 * ((2 ^ (k * v - k) : ℕ) : ℝ) * (M : ℝ) := by
      have hkle : k ≤ k * v := Nat.le_mul_of_pos_right k hv
      have hnat : q ^ k = 4 * 2 ^ (k * v - k) * M := by
        calc q ^ k = (2 ^ v * q_odd) ^ k := by rw [← hq_eq]
          _ = 2 ^ (k * v) * q_odd ^ k := by rw [mul_pow, ← pow_mul, mul_comm v k]
          _ = 2 ^ ((2 + (k * v - k)) + (k - 2)) * q_odd ^ k := by congr 2; omega
          _ = 4 * 2 ^ (k * v - k) * (2 ^ (k - 2) * q_odd ^ k) := by
              rw [pow_add, pow_add]; norm_num; ring
      exact_mod_cast hnat
    have havg_S₁ : (1 / (M : ℝ)) * ∑ r ∈ Finset.Icc 1 M, Φ r =
        (4 / ((q ^ k : ℕ) : ℝ)) * ∑ b ∈ S₁, Φ b := by
      rw [hS₁_eq, hqk_M]
      have h2ne : ((2 ^ (k * v - k) : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    rw [havg_S₁]
    -- Split `S₁` into `Safe₂` and `¬ Safe₂`
    let Safe₂ : ℕ → Prop := fun b =>
      (∀ m ∈ Finset.Icc 1 (2 * H₁), ¬ 2 ^ (k - 1 - v) ∣ b + m) ∧
      (∀ p ∈ q.primeFactors, p ≠ 2 → ∀ m ∈ Finset.Icc 1 (2 * H + 2 * H₁), ¬ p ^ k ∣ b + m)
    have hsplit_S₁ : ∑ b ∈ S₁, Φ b =
        ∑ b ∈ S₁.filter Safe₂, Φ b + ∑ b ∈ S₁.filter (fun b => ¬ Safe₂ b), Φ b :=
      (Finset.sum_filter_add_sum_filter_not S₁ Safe₂ Φ).symm
    rw [hsplit_S₁, mul_add]
    -- Part 1: Safe₂ terms bounded by `32 * K'`
    have hsafe_le : (4 / ((q ^ k : ℕ) : ℝ)) * ∑ b ∈ S₁.filter Safe₂, Φ b ≤ 32 * K' := by
      have hq4 : 4 ≤ q := by obtain ⟨c, hc⟩ := h2q; omega
      have h2k_ge : 4 * (2 * H) ≤ 2 ^ k := by nlinarith
      have h4_2k2 : 4 * 2 ^ (k - 2) = 2 ^ k := by
        calc 4 * 2 ^ (k - 2) = 2 ^ 2 * 2 ^ (k - 2) := by norm_num
          _ = 2 ^ (2 + (k - 2)) := (pow_add 2 2 (k - 2)).symm
          _ = 2 ^ k := by congr 1; omega
      have h2k2_ge : 2 * H ≤ 2 ^ (k - 2) := by omega
      have hpt : ∀ b ∈ S₁.filter Safe₂,
          Φ b ≤ (1 / (H₁ : ℝ)) * ∑ L ∈ Finset.Icc (H₁ + 1) (2 * H₁),
            (4 * avgH g χ t k H b + 4 * avgH g χ t k H (b + L)) := by
        intro b hb
        rw [Finset.mem_filter] at hb
        obtain ⟨hbS₁, hsafe2, hsafeodd⟩ := hb
        rw [Finset.mem_filter] at hbS₁
        obtain ⟨_, hb1, hb2⟩ := hbS₁
        dsimp only [Φ]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun L hL => ?_) (by positivity)
        have hL2 : L ≤ 2 * H₁ := (Finset.mem_Icc.mp hL).2
        -- Both `b` and `b + L` are `GoodClass q k H`
        have hgb : GoodClass q k H b := by
          intro p hp m hm
          by_cases hp2 : p = 2
          · subst hp2
            intro hdiv
            have hmod := Nat.mod_eq_zero_of_dvd hdiv
            have hm2H : m ≤ 2 * H := (Finset.mem_Icc.mp hm).2
            have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
            rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : m < 2 ^ k),
              Nat.mod_eq_of_lt (by omega : b % 2 ^ k + m < 2 ^ k)] at hmod
            omega
          · exact hsafeodd p hp hp2 m (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1, by have := (Finset.mem_Icc.mp hm).2; omega⟩)
        have hgbL : GoodClass q k H (b + L) := by
          intro p hp m hm
          rw [add_assoc]
          by_cases hp2 : p = 2
          · subst hp2
            intro hdiv
            have hmod := Nat.mod_eq_zero_of_dvd hdiv
            have hm2H : m ≤ 2 * H := (Finset.mem_Icc.mp hm).2
            have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
            rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : L + m < 2 ^ k),
              Nat.mod_eq_of_lt (by omega : b % 2 ^ k + (L + m) < 2 ^ k)] at hmod
            omega
          · exact hsafeodd p hp hp2 (L + m) (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hm).1; omega, by have := (Finset.mem_Icc.mp hm).2; omega⟩)
        -- `FMod g χ t M (b + m) = tildeChi g χ t (b + m)` for `m ∈ Icc 1 L`
        have hFeq : ∑ m ∈ Finset.Icc 1 L, FMod g χ t M (b + m) =
            ∑ m ∈ Finset.Icc 1 L, tildeChi g χ t (b + m) := by
          refine Finset.sum_congr rfl fun m hm => ?_
          have hm2H1 : m ∈ Finset.Icc 1 (2 * H₁) :=
            Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1, (Finset.mem_Icc.mp hm).2.trans hL2⟩
          have hbm1 : 1 ≤ b + m := by have := (Finset.mem_Icc.mp hm).1; omega
          refine FMod_eq_tildeChi χ t hqM hM0 hMprimes hbm1 fun p hp => ?_
          have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
          have hMq_eq : M / q = 2 ^ (k - 2 - v) * q_odd ^ (k - 1) := by
            have hMmul : M = (2 ^ (k - 2 - v) * q_odd ^ (k - 1)) * q := by
              rw [hq_eq]
              calc 2 ^ (k - 2) * q_odd ^ k
                  = 2 ^ ((k - 2 - v) + v) * q_odd ^ ((k - 1) + 1) := by congr 2 <;> omega
                _ = 2 ^ (k - 2 - v) * 2 ^ v * (q_odd ^ (k - 1) * q_odd) := by rw [pow_add, pow_succ]
                _ = (2 ^ (k - 2 - v) * q_odd ^ (k - 1)) * (2 ^ v * q_odd) := by ring
            rw [hMmul, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero (NeZero.ne q))]
          rw [hMq_eq, Nat.factorization_mul (by positivity) (pow_ne_zero _ (by omega)),
            Finsupp.add_apply, Nat.factorization_pow, Nat.factorization_pow,
            Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
          by_cases hp2 : p = 2
          · subst hp2
            have hndvd : ¬ 2 ^ (k - 1 - v) ∣ b + m := hsafe2 m hm2H1
            have hlt : (b + m).factorization 2 < k - 1 - v := by
              by_contra hge; push_neg at hge
              exact hndvd ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr hge)
            rw [Nat.Prime.factorization_self Nat.prime_two, mul_one]
            omega
          · have hndvd : ¬ p ^ k ∣ b + m :=
              hsafeodd p hp hp2 m (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1, by have := (Finset.mem_Icc.mp hm).2; omega⟩)
            have hlt : (b + m).factorization p < k := by
              by_contra hge; push_neg at hge
              exact hndvd ((hpprime.pow_dvd_iff_le_factorization (by omega)).mpr hge)
            have hpdvd_qodd : p ∣ q_odd := by
              have hpdq : p ∣ 2 ^ v * q_odd := by rw [← hq_eq]; exact Nat.dvd_of_mem_primeFactors hp
              have hpcop2 : Nat.Coprime p 2 :=
                (Nat.Prime.coprime_iff_not_dvd hpprime).mpr (fun h =>
                  hp2 ((Nat.prime_dvd_prime_iff_eq hpprime Nat.prime_two).mp h))
              exact (hpcop2.pow_right v).dvd_of_dvd_mul_left hpdq
            have hfac_pos : 1 ≤ q_odd.factorization p :=
              hpprime.factorization_pos_of_dvd (by omega) hpdvd_qodd
            have hk1 : (b + m).factorization p ≤ k - 1 := by omega
            calc (b + m).factorization p ≤ (k - 1) * 1 := by omega
              _ ≤ (k - 1) * q_odd.factorization p := Nat.mul_le_mul_left _ hfac_pos
              _ ≤ _ := Nat.le_add_left _ _
        rw [hFeq]
        exact right_diff_bound g χ t hH₁_pos h4H₁ hL hgb hgbL
      have hsum_safe : ∑ b ∈ S₁.filter Safe₂, Φ b ≤ 8 * K' * ((q ^ k : ℕ) : ℝ) :=
        (Finset.sum_le_sum hpt).trans
          (hsum_diff_sub _ ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)))
      calc (4 / ((q ^ k : ℕ) : ℝ)) * ∑ b ∈ S₁.filter Safe₂, Φ b
          ≤ (4 / ((q ^ k : ℕ) : ℝ)) * (8 * K' * ((q ^ k : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_safe (by positivity)
        _ = 32 * K' := by field_simp; ring
    -- Part 2: `¬ Safe₂` terms bounded by `2`
    have hbad_le : (4 / ((q ^ k : ℕ) : ℝ)) * ∑ b ∈ S₁.filter (fun b => ¬ Safe₂ b), Φ b ≤ 2 := by
      have hsum_bad : ∑ b ∈ S₁.filter (fun b => ¬ Safe₂ b), Φ b ≤
          ((S₁.filter (fun b => ¬ Safe₂ b)).card : ℝ) * (4 * (H₁ : ℝ) ^ 2) := by
        calc ∑ b ∈ S₁.filter (fun b => ¬ Safe₂ b), Φ b
            ≤ ∑ _b ∈ S₁.filter (fun b => ¬ Safe₂ b), (4 * (H₁ : ℝ) ^ 2) :=
              Finset.sum_le_sum fun b _ => hPhi_le M hqM hMqk b
          _ = ((S₁.filter (fun b => ¬ Safe₂ b)).card : ℝ) * (4 * (H₁ : ℝ) ^ 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      -- Split `¬ Safe₂` into `2`-bad (counted via `sum_quarter_interval_eq`) and odd-bad
      let Bad2 : ℕ → Prop := fun b => ∃ m ∈ Finset.Icc 1 (2 * H₁), 2 ^ (k - 1 - v) ∣ b + m
      let BadOdd : ℕ → Prop := fun b =>
        ∃ p ∈ q.primeFactors, p ≠ 2 ∧ ∃ m ∈ Finset.Icc 1 (2 * H + 2 * H₁), p ^ k ∣ b + m
      have hcard_union : (S₁.filter (fun b => ¬ Safe₂ b)).card ≤
          (S₁.filter Bad2).card + (S₁.filter BadOdd).card := by
        refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
        intro b hb
        have hbS₁ : b ∈ S₁ := (Finset.mem_filter.mp hb).1
        have hbNot : ¬ Safe₂ b := (Finset.mem_filter.mp hb).2
        by_cases h1 : Bad2 b
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hbS₁, h1⟩)
        · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hbS₁, ?_⟩)
          by_contra h2
          exact hbNot ⟨by simpa [Bad2] using h1, by simpa [BadOdd] using h2⟩
      -- Bound `(S₁.filter Bad2).card` using `sum_quarter_interval_eq`
      have hbad2_card : ((S₁.filter Bad2).card : ℝ) ≤
          ((2 ^ (k * v - k) : ℕ) : ℝ) * ((2 * H₁ * (M / 2 ^ (k - 1 - v)) : ℕ) : ℝ) := by
        have h2kv_dvd_M : 2 ^ (k - 1 - v) ∣ M :=
          (Nat.pow_dvd_pow 2 (by omega : k - 1 - v ≤ k - 2)).trans (dvd_mul_right _ _)
        have hper_ind : ∀ n, (if Bad2 (n + M) then (1 : ℝ) else 0) = (if Bad2 n then 1 else 0) := by
          intro n
          have hiff : Bad2 (n + M) ↔ Bad2 n := by
            refine exists_congr fun m => and_congr_right fun _ => ?_
            rw [show n + M + m = (n + m) + M by ring]
            exact ⟨fun h => (Nat.dvd_add_left h2kv_dvd_M).mp h, fun h => dvd_add h h2kv_dvd_M⟩
          simp [hiff]
        have hcard_eq : ((S₁.filter Bad2).card : ℝ) =
            ((2 ^ (k * v - k) : ℕ) : ℝ) * (((Finset.Icc 1 M).filter Bad2).card : ℝ) := by
          have h := sum_quarter_interval_eq hv hk2 hqodd_pos hcop2
            (fun n => if Bad2 n then (1 : ℝ) else 0) hper_ind
          have h1 : ∀ s : Finset ℕ, ∑ n ∈ s, (if Bad2 n then (1 : ℝ) else 0) =
              ((s.filter Bad2).card : ℝ) := fun s => by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [h1, h1] at h
          simpa [S₁, M, ← hq_eq] using h
        rw [hcard_eq]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hsub : (Finset.Icc 1 M).filter Bad2 ⊆
            (Finset.Icc 1 (2 * H₁)).biUnion (fun m => (Finset.Icc 1 M).filter (fun b => 2 ^ (k - 1 - v) ∣ b + m)) := by
          intro b hb
          rw [Finset.mem_filter] at hb
          obtain ⟨hbI, m, hm, hdvd⟩ := hb
          exact Finset.mem_biUnion.mpr ⟨m, hm, Finset.mem_filter.mpr ⟨hbI, hdvd⟩⟩
        have hle_nat : ((Finset.Icc 1 M).filter Bad2).card ≤ 2 * H₁ * (M / 2 ^ (k - 1 - v)) := by
          refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
          have hterm : ∀ m ∈ Finset.Icc 1 (2 * H₁),
              ((Finset.Icc 1 M).filter (fun b => 2 ^ (k - 1 - v) ∣ b + m)).card = M / 2 ^ (k - 1 - v) :=
            fun m _ => card_Icc_dvd_shift (Nat.one_le_pow _ 2 (by norm_num)) h2kv_dvd_M m
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, smul_eq_mul, Nat.add_sub_cancel]
        exact_mod_cast hle_nat
      -- Bound `(S₁.filter BadOdd).card ≤ q * (3 * H) * (q^k / 3^k)`
      have hbadodd_card : ((S₁.filter BadOdd).card : ℝ) ≤
          ((q * (3 * H) * (q ^ k / 3 ^ k) : ℕ) : ℝ) := by
        have hsub : S₁.filter BadOdd ⊆ (Finset.Icc 1 (q ^ k)).filter BadOdd :=
          Finset.filter_subset_filter _ (Finset.filter_subset _ _)
        exact_mod_cast (Finset.card_le_card hsub).trans hodd_bad_card
      -- Term 2a: `(4 / q^k) * Bad2 * 4 H₁^2 ≤ 1`
      have hterm2a : (4 / ((q ^ k : ℕ) : ℝ)) *
          (((2 ^ (k * v - k) : ℕ) : ℝ) * ((2 * H₁ * (M / 2 ^ (k - 1 - v)) : ℕ) : ℝ)) *
          (4 * (H₁ : ℝ) ^ 2) ≤ 1 := by
        have h2kv_ge_H : (H : ℝ) ≤ ((2 ^ (k - 1 - v) : ℕ) : ℝ) := by
          have hnat : H ≤ 2 ^ (k - 1 - v) := by
            have hmul : 2 * 2 ^ v * 2 ^ (k - 1 - v) = 2 ^ k := by
              calc 2 * 2 ^ v * 2 ^ (k - 1 - v) = 2 ^ (1 + v + (k - 1 - v)) := by
                    rw [pow_add, pow_add, pow_one]
                _ = 2 ^ k := by congr 1; omega
            have h1 : 2 * H * 2 ^ v ≤ 2 * H * q := Nat.mul_le_mul_left _ h2v_le_q
            have h2 : 2 * 2 ^ v * H ≤ 2 * 2 ^ v * 2 ^ (k - 1 - v) := by linarith
            exact Nat.le_of_mul_le_mul_left h2 (by positivity)
          exact_mod_cast hnat
        have hMdiv : ((M / 2 ^ (k - 1 - v) : ℕ) : ℝ) ≤ (M : ℝ) / ((2 ^ (k - 1 - v) : ℕ) : ℝ) := by
          rw [le_div_iff₀ (by positivity : (0 : ℝ) < ((2 ^ (k - 1 - v) : ℕ) : ℝ))]
          exact_mod_cast Nat.div_mul_le_self M (2 ^ (k - 1 - v))
        have h8H₁ : 8 * (H₁ : ℝ) ^ 3 ≤ (H : ℝ) := by
          have hnat : 8 * H₁ ^ 3 ≤ H := by
            have h5 : 8 ≤ H₁ ^ 5 := by
              calc 8 ≤ 48 ^ 5 := by norm_num
                _ ≤ H₁ ^ 5 := Nat.pow_le_pow_left hH1 5
            calc 8 * H₁ ^ 3 ≤ H₁ ^ 5 * H₁ ^ 3 := Nat.mul_le_mul_right _ h5
              _ = H₁ ^ 8 := by ring
              _ ≤ H := hH₁_pow
          exact_mod_cast hnat
        calc (4 / ((q ^ k : ℕ) : ℝ)) *
              (((2 ^ (k * v - k) : ℕ) : ℝ) * ((2 * H₁ * (M / 2 ^ (k - 1 - v)) : ℕ) : ℝ)) *
              (4 * (H₁ : ℝ) ^ 2)
            = (4 / (4 * ((2 ^ (k * v - k) : ℕ) : ℝ) * (M : ℝ))) *
              (((2 ^ (k * v - k) : ℕ) : ℝ) * (2 * (H₁ : ℝ) * ((M / 2 ^ (k - 1 - v) : ℕ) : ℝ))) *
              (4 * (H₁ : ℝ) ^ 2) := by rw [hqk_M]; push_cast; ring
          _ = 8 * (H₁ : ℝ) ^ 3 * (((M / 2 ^ (k - 1 - v) : ℕ) : ℝ) / (M : ℝ)) := by
              have h2ne : ((2 ^ (k * v - k) : ℕ) : ℝ) ≠ 0 := by positivity
              field_simp; ring
          _ ≤ 8 * (H₁ : ℝ) ^ 3 * (((M : ℝ) / ((2 ^ (k - 1 - v) : ℕ) : ℝ)) / (M : ℝ)) := by
              refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hMdiv hMpos.le) (by positivity)
          _ = 8 * (H₁ : ℝ) ^ 3 / ((2 ^ (k - 1 - v) : ℕ) : ℝ) := by
              rw [div_div_cancel_left' hMpos.ne']; ring
          _ ≤ 8 * (H₁ : ℝ) ^ 3 / (H : ℝ) :=
              div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast (by omega : 0 < H)) h2kv_ge_H
          _ ≤ 1 := by
              rw [div_le_one (by exact_mod_cast (by omega : 0 < H))]
              exact h8H₁
      -- Term 2b: `(4 / q^k) * BadOdd * 4 H₁^2 ≤ 1`
      have hterm2b : (4 / ((q ^ k : ℕ) : ℝ)) * ((q * (3 * H) * (q ^ k / 3 ^ k) : ℕ) : ℝ) *
          (4 * (H₁ : ℝ) ^ 2) ≤ 1 := by
        have hdiv : ((q ^ k / 3 ^ k : ℕ) : ℝ) ≤ ((q ^ k : ℕ) : ℝ) / ((3 ^ k : ℕ) : ℝ) := by
          rw [le_div_iff₀ (by positivity : (0 : ℝ) < ((3 ^ k : ℕ) : ℝ))]
          exact_mod_cast Nat.div_mul_le_self (q ^ k) (3 ^ k)
        calc (4 / ((q ^ k : ℕ) : ℝ)) * ((q * (3 * H) * (q ^ k / 3 ^ k) : ℕ) : ℝ) * (4 * (H₁ : ℝ) ^ 2)
            = 48 * (q : ℝ) * (H : ℝ) * (H₁ : ℝ) ^ 2 * (((q ^ k / 3 ^ k : ℕ) : ℝ) / ((q ^ k : ℕ) : ℝ)) := by
              push_cast; field_simp; ring
          _ ≤ 48 * (q : ℝ) * (H : ℝ) * (H₁ : ℝ) ^ 2 *
                ((((q ^ k : ℕ) : ℝ) / ((3 ^ k : ℕ) : ℝ)) / ((q ^ k : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hdiv hqk_pos.le) (by positivity)
          _ = 48 * (q : ℝ) * (H : ℝ) * (H₁ : ℝ) ^ 2 / ((3 ^ k : ℕ) : ℝ) := by
              rw [div_div_cancel_left' hqk_pos.ne']; ring
          _ ≤ 1 := by
              rw [div_le_one (by positivity)]
              exact_mod_cast h3k_bound
      have hcard_R : ((S₁.filter (fun b => ¬ Safe₂ b)).card : ℝ) ≤
          ((2 ^ (k * v - k) : ℕ) : ℝ) * ((2 * H₁ * (M / 2 ^ (k - 1 - v)) : ℕ) : ℝ) +
          ((q * (3 * H) * (q ^ k / 3 ^ k) : ℕ) : ℝ) := by
        have h1 : ((S₁.filter (fun b => ¬ Safe₂ b)).card : ℝ) ≤
            ((S₁.filter Bad2).card : ℝ) + ((S₁.filter BadOdd).card : ℝ) := by exact_mod_cast hcard_union
        exact h1.trans (add_le_add hbad2_card hbadodd_card)
      calc (4 / ((q ^ k : ℕ) : ℝ)) * ∑ b ∈ S₁.filter (fun b => ¬ Safe₂ b), Φ b
          ≤ (4 / ((q ^ k : ℕ) : ℝ)) * (((S₁.filter (fun b => ¬ Safe₂ b)).card : ℝ) * (4 * (H₁ : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hsum_bad (by positivity)
        _ ≤ (4 / ((q ^ k : ℕ) : ℝ)) *
              ((((2 ^ (k * v - k) : ℕ) : ℝ) * ((2 * H₁ * (M / 2 ^ (k - 1 - v)) : ℕ) : ℝ) +
                ((q * (3 * H) * (q ^ k / 3 ^ k) : ℕ) : ℝ)) * (4 * (H₁ : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_R (by positivity)) (by positivity)
        _ = (4 / ((q ^ k : ℕ) : ℝ)) *
              (((2 ^ (k * v - k) : ℕ) : ℝ) * ((2 * H₁ * (M / 2 ^ (k - 1 - v)) : ℕ) : ℝ)) * (4 * (H₁ : ℝ) ^ 2) +
            (4 / ((q ^ k : ℕ) : ℝ)) * ((q * (3 * H) * (q ^ k / 3 ^ k) : ℕ) : ℝ) * (4 * (H₁ : ℝ) ^ 2) := by ring
        _ ≤ 1 + 1 := add_le_add hterm2a hterm2b
        _ = 2 := by norm_num
    linarith
  · -- Odd `q` (`¬ 2 ∣ q`): take `M = q^k` directly!
    set M : ℕ := q ^ k
    have hqM : q ∣ M := dvd_pow_self q (by omega)
    have hqi_dvd : ∀ i : ℕ, q ^ (i + 1) ≤ H₁ * q → q ^ (i + 1) ∣ M := by
      intro i hi
      have hpow : q ^ (i + 1) ≤ q ^ k := by
        calc q ^ (i + 1) ≤ H₁ * q := hi
          _ ≤ 2 * H * q := by nlinarith
          _ ≤ 2 ^ k := h2H_nat
          _ ≤ q ^ k := Nat.pow_le_pow_left (by omega) k
      exact Nat.pow_dvd_pow q ((Nat.pow_le_pow_iff_right (by omega : 1 < q)).mp hpow)
    refine ⟨M, hqM, dvd_rfl, hqk0, hqi_dvd, ?_⟩
    let Φ : ℕ → ℝ := fun b =>
      (1 / (H₁ : ℝ)) * ∑ L ∈ Finset.Icc (H₁ + 1) (2 * H₁),
        ‖∑ m ∈ Finset.Icc 1 L, FMod g χ t M (b + m)‖ ^ 2
    let Safe : ℕ → Prop := fun b =>
      ∀ p ∈ q.primeFactors, ∀ m ∈ Finset.Icc 1 (2 * H + 2 * H₁), ¬ p ^ k ∣ b + m
    have hsplit : ∑ b ∈ Finset.Icc 1 M, Φ b =
        ∑ b ∈ (Finset.Icc 1 M).filter Safe, Φ b +
        ∑ b ∈ (Finset.Icc 1 M).filter (fun b => ¬ Safe b), Φ b :=
      (Finset.sum_filter_add_sum_filter_not _ Safe Φ).symm
    rw [show (1 / (M : ℝ)) * ∑ a ∈ Finset.Icc 1 M, (1 / (H₁ : ℝ)) *
          ∑ L ∈ Finset.Icc (H₁ + 1) (2 * H₁), ‖∑ m ∈ Finset.Icc 1 L, FMod g χ t M (a + m)‖ ^ 2 =
        (1 / (M : ℝ)) * ∑ a ∈ Finset.Icc 1 M, Φ a from rfl, hsplit, mul_add]
    have hsafe_le : (1 / (M : ℝ)) * ∑ b ∈ (Finset.Icc 1 M).filter Safe, Φ b ≤ 8 * K' := by
      have hpt : ∀ b ∈ (Finset.Icc 1 M).filter Safe,
          Φ b ≤ (1 / (H₁ : ℝ)) * ∑ L ∈ Finset.Icc (H₁ + 1) (2 * H₁),
            (4 * avgH g χ t k H b + 4 * avgH g χ t k H (b + L)) := by
        intro b hb
        have hsafe := (Finset.mem_filter.mp hb).2
        dsimp only [Φ]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun L hL => ?_) (by positivity)
        have hL2 : L ≤ 2 * H₁ := (Finset.mem_Icc.mp hL).2
        have hgb : GoodClass q k H b := fun p hp m hm =>
          hsafe p hp m (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1, by have := (Finset.mem_Icc.mp hm).2; omega⟩)
        have hgbL : GoodClass q k H (b + L) := fun p hp m hm => by
          rw [add_assoc]
          exact hsafe p hp (L + m) (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hm).1; omega, by have := (Finset.mem_Icc.mp hm).2; omega⟩)
        have hFeq : ∑ m ∈ Finset.Icc 1 L, FMod g χ t M (b + m) =
            ∑ m ∈ Finset.Icc 1 L, tildeChi g χ t (b + m) := by
          refine Finset.sum_congr rfl fun m hm => ?_
          exact (tildeChi_eq_FMod_of_good χ t hk hgb
            (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1, by have := (Finset.mem_Icc.mp hm).2; omega⟩)).symm
        rw [hFeq]
        exact right_diff_bound g χ t hH₁_pos h4H₁ hL hgb hgbL
      have hsum_safe : ∑ b ∈ (Finset.Icc 1 M).filter Safe, Φ b ≤ 8 * K' * (M : ℝ) :=
        (Finset.sum_le_sum hpt).trans (hsum_diff_sub _ (Finset.filter_subset _ _))
      calc (1 / (M : ℝ)) * ∑ b ∈ (Finset.Icc 1 M).filter Safe, Φ b
          ≤ (1 / (M : ℝ)) * (8 * K' * (M : ℝ)) := mul_le_mul_of_nonneg_left hsum_safe (by positivity)
        _ = 8 * K' := by field_simp
    have hbad_le : (1 / (M : ℝ)) * ∑ b ∈ (Finset.Icc 1 M).filter (fun b => ¬ Safe b), Φ b ≤ 1 := by
      have hbad_eq : (Finset.Icc 1 M).filter (fun b => ¬ Safe b) ⊆
          (Finset.Icc 1 M).filter (fun b =>
            ∃ p ∈ q.primeFactors, p ≠ 2 ∧ ∃ m ∈ Finset.Icc 1 (2 * H + 2 * H₁), p ^ k ∣ b + m) := by
        intro b hb
        rw [Finset.mem_filter] at hb ⊢
        refine ⟨hb.1, ?_⟩
        have hnot := hb.2
        simp only [Safe, not_forall, not_not] at hnot
        obtain ⟨p, hp, m, hm, hdvd⟩ := hnot
        have hp2 : p ≠ 2 := fun h => h2q (h ▸ Nat.dvd_of_mem_primeFactors hp)
        exact ⟨p, hp, hp2, m, hm, hdvd⟩
      have hcard_le : (((Finset.Icc 1 M).filter (fun b => ¬ Safe b)).card : ℝ) ≤
          ((q * (3 * H) * (M / 3 ^ k) : ℕ) : ℝ) := by
        exact_mod_cast (Finset.card_le_card hbad_eq).trans hodd_bad_card
      have hdiv : ((M / 3 ^ k : ℕ) : ℝ) ≤ (M : ℝ) / ((3 ^ k : ℕ) : ℝ) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < ((3 ^ k : ℕ) : ℝ))]
        exact_mod_cast Nat.div_mul_le_self M (3 ^ k)
      have hsum_bad : ∑ b ∈ (Finset.Icc 1 M).filter (fun b => ¬ Safe b), Φ b ≤
          (((Finset.Icc 1 M).filter (fun b => ¬ Safe b)).card : ℝ) * (4 * (H₁ : ℝ) ^ 2) := by
        calc ∑ b ∈ (Finset.Icc 1 M).filter (fun b => ¬ Safe b), Φ b
            ≤ ∑ _b ∈ (Finset.Icc 1 M).filter (fun b => ¬ Safe b), (4 * (H₁ : ℝ) ^ 2) :=
              Finset.sum_le_sum fun b _ => hPhi_le M hqM dvd_rfl b
          _ = (((Finset.Icc 1 M).filter (fun b => ¬ Safe b)).card : ℝ) * (4 * (H₁ : ℝ) ^ 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      calc (1 / (M : ℝ)) * ∑ b ∈ (Finset.Icc 1 M).filter (fun b => ¬ Safe b), Φ b
          ≤ (1 / (M : ℝ)) * (((q * (3 * H) * (M / 3 ^ k) : ℕ) : ℝ) * (4 * (H₁ : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left (hsum_bad.trans (mul_le_mul_of_nonneg_right hcard_le (by positivity))) (by positivity)
        _ = 12 * (q : ℝ) * (H : ℝ) * (H₁ : ℝ) ^ 2 * (((M / 3 ^ k : ℕ) : ℝ) / (M : ℝ)) := by
            push_cast; field_simp; ring
        _ ≤ 12 * (q : ℝ) * (H : ℝ) * (H₁ : ℝ) ^ 2 * (((M : ℝ) / ((3 ^ k : ℕ) : ℝ)) / (M : ℝ)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hdiv hqk_pos.le) (by positivity)
        _ = 12 * (q : ℝ) * (H : ℝ) * (H₁ : ℝ) ^ 2 / ((3 ^ k : ℕ) : ℝ) := by
            rw [div_div_cancel_left' hqk_pos.ne']; ring
        _ ≤ 48 * (q : ℝ) * (H : ℝ) * (H₁ : ℝ) ^ 2 / ((3 ^ k : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right (by
              have hnn : (0 : ℝ) ≤ (q : ℝ) * (H : ℝ) * (H₁ : ℝ) ^ 2 := by positivity
              linarith) (by positivity)
        _ ≤ 1 := by
            rw [div_le_one (by positivity)]
            exact_mod_cast h3k_bound
    linarith

/-! ### Exact diagonal block evaluation and uniform contradiction -/

/-- For `d = q^i` and any `x`, the interval `(x, x + d]` contains a unique multiple of `d`,
namely `d * (x / d + 1)`. -/
lemma sum_chiPart_block {q i : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (a L : ℕ) :
    ∑ m ∈ Finset.Icc (L + 1) (L + q ^ i), chiPart q χ (q ^ i) (a + m) =
      χ ((((a + L) / q ^ i + 1 : ℕ) : ZMod q)) := by
  set d := q ^ i
  have hd : 1 ≤ d := Nat.one_le_pow i q (Nat.pos_of_ne_zero (NeZero.ne q))
  have hshift : ∑ m ∈ Finset.Icc (L + 1) (L + d), chiPart q χ d (a + m) =
      ∑ r ∈ Finset.Icc 1 d, chiPart q χ d ((a + L) + r) := by
    refine Finset.sum_bij (fun m _ => m - L) ?_ ?_ ?_ ?_
    · intro m hm; dsimp only; rw [Finset.mem_Icc] at hm ⊢; omega
    · intro m₁ hm₁ m₂ hm₂ heq; dsimp only at heq; rw [Finset.mem_Icc] at hm₁ hm₂; omega
    · intro r hr; rw [Finset.mem_Icc] at hr
      exact ⟨L + r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
    · intro m hm; dsimp only; rw [Finset.mem_Icc] at hm
      congr 1; omega
  rw [hshift]
  set x := a + L
  set r₀ := d - x % d
  have hmod_lt : x % d < d := Nat.mod_lt x hd
  have hr₀_mem : r₀ ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hxr₀ : x + r₀ = d * (x / d + 1) := by
    have hdm := Nat.div_add_mod x d
    rw [Nat.mul_succ]
    omega
  rw [Finset.sum_eq_single r₀]
  · unfold chiPart
    rw [if_pos ⟨x / d + 1, hxr₀⟩, hxr₀, Nat.mul_div_cancel_left _ hd]
  · intro r hr hne
    rw [Finset.mem_Icc] at hr
    unfold chiPart
    rw [if_neg]
    intro ⟨u, hu⟩
    set v := x / d + 1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hdiff : r₀ - r = d * (v - u) := by
        rw [Nat.mul_sub_left_distrib]
        omega
      have hvgt : 1 ≤ v - u := by
        by_contra h0
        have hvu : v - u = 0 := by omega
        rw [hvu, mul_zero] at hdiff
        omega
      have hge : d ≤ d * (v - u) := Nat.le_mul_of_pos_right d hvgt
      omega
    · have hdiff : r - r₀ = d * (u - v) := by
        rw [Nat.mul_sub_left_distrib]
        omega
      have hugt : 1 ≤ u - v := by
        by_contra h0
        have huv : u - v = 0 := by omega
        rw [huv, mul_zero] at hdiff
        omega
      have hge : d ≤ d * (u - v) := Nat.le_mul_of_pos_right d hugt
      omega
  · intro h; exact absurd hr₀_mem h

/-- Exact evaluation of the shifted diagonal block sum over `a ∈ [1, M]`. -/
lemma sum_diag_block_eq {q M i : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hqiM : q ^ (i + 1) ∣ M) (L : ℕ) :
    ∑ a ∈ Finset.Icc 1 M,
      ‖∑ m ∈ Finset.Icc (L + 1) (L + q ^ i), chiPart q χ (q ^ i) (a + m)‖ ^ 2 =
      ((M / q : ℕ) : ℝ) * (Nat.totient q : ℝ) := by
  set d := q ^ i
  have hd : 1 ≤ d := Nat.one_le_pow i q (Nat.pos_of_ne_zero (NeZero.ne q))
  have hqpos : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hqd_eq : q * d = q ^ (i + 1) := by rw [pow_succ, mul_comm]
  have hqd_dvd : q * d ∣ M := hqd_eq ▸ hqiM
  let ψ : ℕ → ℝ := fun x => ‖χ ((x / d + 1 : ℕ) : ZMod q)‖ ^ 2
  have hψ_per : ∀ x, ψ (x + q * d) = ψ x := fun x => by
    dsimp only [ψ]
    rw [Nat.add_mul_div_right x q hd]
    congr 2
    push_cast
    simp [ZMod.natCast_self]
  have hterm : ∀ a : ℕ,
      ‖∑ m ∈ Finset.Icc (L + 1) (L + d), chiPart q χ d (a + m)‖ ^ 2 = ψ (a + L) := fun a => by
    rw [sum_chiPart_block χ a L]
  simp_rw [hterm]
  rcases Nat.eq_zero_or_pos M with rfl | hMpos
  · simp
  rw [sum_Icc_shift_periodic hMpos ψ (periodic_of_dvd ψ hψ_per hqd_dvd) L,
    sum_Icc_eq_mul_sum_range_of_periodic (Nat.mul_pos hqpos hd) hqd_dvd ψ hψ_per]
  -- Evaluate `∑ x ∈ Finset.range (q * d), ψ x = d * φ(q)`
  have hrange : ∑ x ∈ Finset.range (q * d), ψ x = (d : ℝ) * (Nat.totient q : ℝ) := by
    have hbij : ∑ x ∈ Finset.range (q * d), ψ x =
        ∑ p ∈ Finset.range q ×ˢ Finset.range d, ‖χ ((p.1 + 1 : ℕ) : ZMod q)‖ ^ 2 := by
      symm
      refine Finset.sum_bij (fun p _ => p.1 * d + p.2) ?_ ?_ ?_ ?_
      · intro ⟨u, s⟩ hp
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
        rw [Finset.mem_range]
        calc u * d + s < u * d + d := Nat.add_lt_add_left hp.2 _
          _ = (u + 1) * d := by ring
          _ ≤ q * d := Nat.mul_le_mul_right d hp.1
      · intro ⟨u₁, s₁⟩ hp₁ ⟨u₂, s₂⟩ hp₂ heq
        dsimp only at heq
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp₁ hp₂
        have hu : u₁ = u₂ := by
          have := congrArg (· / d) heq
          dsimp only at this
          rw [mul_comm u₁ d, mul_comm u₂ d, Nat.mul_add_div hd, Nat.mul_add_div hd,
            Nat.div_eq_of_lt hp₁.2, Nat.div_eq_of_lt hp₂.2, add_zero, add_zero] at this
          exact this
        have hs : s₁ = s₂ := by rw [hu] at heq; omega
        exact Prod.ext hu hs
      · intro x hx
        rw [Finset.mem_range] at hx
        refine ⟨(x / d, x % d), ?_, ?_⟩
        · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
          exact ⟨(Nat.div_lt_iff_lt_mul hd).mpr hx, Nat.mod_lt x hd⟩
        · dsimp only
          rw [mul_comm (x / d) d, Nat.div_add_mod]
      · intro ⟨u, s⟩ hp
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
        dsimp only [ψ]
        rw [mul_comm u d, Nat.mul_add_div hd, Nat.div_eq_of_lt hp.2, add_zero]
    rw [hbij, Finset.sum_product]
    simp_rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    congr 1
    have hchi_sum : ∑ u ∈ Finset.range q, ‖χ ((u + 1 : ℕ) : ZMod q)‖ ^ 2 =
        ∑ x : ZMod q, ‖χ x‖ ^ 2 := by
      have h1 : ∑ u ∈ Finset.range q, ‖χ ((u + 1 : ℕ) : ZMod q)‖ ^ 2 =
          ∑ b ∈ Finset.Icc 1 q, ‖χ (b : ZMod q)‖ ^ 2 := by
        refine Finset.sum_bij (fun u _ => u + 1) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro u hu; dsimp only; rw [Finset.mem_range] at hu; rw [Finset.mem_Icc]; omega
        · intro _ _ _ _ h; dsimp only at h; omega
        · intro b hb; rw [Finset.mem_Icc] at hb
          exact ⟨b - 1, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
      rw [h1, sum_Icc_eq_sum_zmod (fun x : ZMod q => ‖χ x‖ ^ 2)]
    rw [hchi_sum,
      Selberg.LargeSieve.sum_zmod_eq_sum_units (fun x : ZMod q => ‖χ x‖ ^ 2) (fun x hx => by
        dsimp only
        rw [MulChar.map_nonunit χ hx, norm_zero, zero_pow (by norm_num)])]
    have hunit : ∀ u : (ZMod q)ˣ, ‖χ (u : ZMod q)‖ ^ 2 = 1 := fun u => by
      rw [DirichletCharacter.unit_norm_eq_one χ u, one_pow]
    simp_rw [hunit, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      ZMod.card_units_eq_totient]
  rw [hrange, ← mul_assoc]
  congr 1
  have hmul : (M / (q * d)) * d = M / q := by
    obtain ⟨c, rfl⟩ := hqd_dvd
    rw [Nat.mul_div_cancel_left c (Nat.mul_pos hqpos hd),
      show q * d * c = q * (d * c) by ring, Nat.mul_div_cancel_left _ hqpos, mul_comm]
  exact_mod_cast hmul

set_option maxHeartbeats 800000 in
/-- Uniform contradiction from `(4.6)` (`ContraFalseUniform`, used by both `M04G` and `M04H`). -/
theorem contra_false_uniform_impl : ContraFalseUniform := by
  intro q _ K' hK'
  set N : ℕ := Nat.ceil (12 * (q : ℝ) * (32 * K' + 2)) + 1
  set M₀ : ℕ := max 48 (4 * q ^ N)
  have hM₀_pos : 1 ≤ M₀ := le_trans (by norm_num : 1 ≤ 48) (le_max_left _ _)
  refine ⟨M₀ ^ 8, Nat.one_le_pow 8 M₀ hM₀_pos, ?_⟩
  intro g _hg hgunit χ hprim t H k hH hk h2 h4 hbound
  set H₁ := Nat.sqrt (Nat.sqrt (Nat.sqrt H))
  have hM₀_le : M₀ ≤ H₁ := le_iter_sqrt hH
  have hH₁_48 : 48 ≤ H₁ := (le_max_left _ _).trans hM₀_le
  have hH₁_qN : 4 * q ^ N ≤ H₁ := (le_max_right _ _).trans hM₀_le
  have hH₁_pos : 1 ≤ H₁ := by omega
  have hH₁_Rpos : (0 : ℝ) < (H₁ : ℝ) := by exact_mod_cast hH₁_pos
  have hq2 : 2 ≤ q := by
    have h4H : 4 * H ≤ q ^ k := by exact_mod_cast h4
    have hH1 : 1 ≤ H := le_trans (Nat.one_le_pow 8 M₀ hM₀_pos) hH
    by_contra hlt
    have hq1 : q = 1 := by have := NeZero.ne q; omega
    rw [hq1, one_pow] at h4H
    omega
  have hq3 : 3 ≤ q := three_le_of_primitive hprim hq2
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  obtain ⟨M, hqM, hMqk, hM0, hqi_dvd, hfull⟩ :=
    reduction_to_full_FMod hgunit χ hprim t hK' hk hH₁_48 h2 h4 hbound
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM0)
  have hMprimes : ∀ p : ℕ, p.Prime → p ∣ M → p ∣ q := fun p hp h =>
    hp.dvd_of_dvd_pow (h.trans hMqk)
  set K₂ : ℝ := 32 * K' + 2
  -- Rewrite the `M`-sum using Granville's diagonal identity (`sum_norm_sq_FMod_eq_diag`)
  have hdiag_bound :
      ∑ i ∈ Finset.range N,
        ∑ L ∈ Finset.Icc (H₁ + 1) (2 * H₁),
          ∑ a ∈ Finset.Icc 1 M, ‖∑ m ∈ Finset.Icc 1 L, chiPart q χ (q ^ i) (a + m)‖ ^ 2
        ≤ K₂ * (H₁ : ℝ) * (M : ℝ) := by
    have h1 : ∑ L ∈ Finset.Icc (H₁ + 1) (2 * H₁),
        ∑ a ∈ Finset.Icc 1 M, ‖∑ m ∈ Finset.Icc 1 L, FMod g χ t M (a + m)‖ ^ 2
        ≤ K₂ * (H₁ : ℝ) * (M : ℝ) := by
      have hcomm : (1 / (M : ℝ)) * ∑ a ∈ Finset.Icc 1 M,
          (1 / (H₁ : ℝ)) * ∑ L ∈ Finset.Icc (H₁ + 1) (2 * H₁),
            ‖∑ m ∈ Finset.Icc 1 L, FMod g χ t M (a + m)‖ ^ 2 =
          (∑ L ∈ Finset.Icc (H₁ + 1) (2 * H₁),
            ∑ a ∈ Finset.Icc 1 M, ‖∑ m ∈ Finset.Icc 1 L, FMod g χ t M (a + m)‖ ^ 2) /
          ((H₁ : ℝ) * (M : ℝ)) := by
        rw [← Finset.mul_sum, Finset.sum_comm, ← mul_assoc, one_div_mul_one_div,
          one_div_mul_eq_div, mul_comm (M : ℝ)]
      rw [hcomm, div_le_iff₀ (mul_pos hH₁_Rpos hMpos)] at hfull
      linarith
    have hdiag_eq : ∀ L : ℕ,
        ∑ a ∈ Finset.Icc 1 M, ‖∑ m ∈ Finset.Icc 1 L, FMod g χ t M (a + m)‖ ^ 2 =
          ∑ d ∈ (M / q).divisors, ∑ a ∈ Finset.Icc 1 M,
            ‖∑ m ∈ Finset.Icc 1 L, chiPart q χ d (a + m)‖ ^ 2 :=
      fun L => sum_norm_sq_FMod_eq_diag hgunit hprim t hqM hM0 hMprimes L
    simp_rw [hdiag_eq] at h1
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun L _ => ?_).trans h1
    have hMq0 : M / q ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hM0) hqM) (by omega)).ne'
    have himg : ∑ i ∈ Finset.range N, ∑ a ∈ Finset.Icc 1 M,
          ‖∑ m ∈ Finset.Icc 1 L, chiPart q χ (q ^ i) (a + m)‖ ^ 2 =
        ∑ d ∈ (Finset.range N).image (fun i => q ^ i), ∑ a ∈ Finset.Icc 1 M,
          ‖∑ m ∈ Finset.Icc 1 L, chiPart q χ d (a + m)‖ ^ 2 := by
      rw [Finset.sum_image]
      intro i₁ _ i₂ _ heq
      exact Nat.pow_right_injective (by omega : 2 ≤ q) heq
    rw [himg]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    intro d hd
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hd
    rw [Finset.mem_range] at hi
    rw [Nat.mem_divisors]
    refine ⟨?_, hMq0⟩
    have hqile : q ^ (i + 1) ≤ H₁ * q := by
      have : q ^ i ≤ q ^ N := Nat.pow_le_pow_right (by omega) hi.le
      rw [pow_succ]
      nlinarith
    have hqM_i : q ^ (i + 1) ∣ M := hqi_dvd i hqile
    obtain ⟨c, hc⟩ := hqM_i
    refine ⟨c, ?_⟩
    rw [hc, pow_succ, mul_assoc, mul_comm q c, ← mul_assoc,
      Nat.mul_div_cancel _ (by omega : 0 < q)]
  -- Difference `L ↦ L + q^i` for `L ∈ L_sub := Icc (H₁ + 1) (H₁ + H₁ / 2)`
  set L_sub : Finset ℕ := Finset.Icc (H₁ + 1) (H₁ + H₁ / 2)
  have hdiff_upper :
      ∑ i ∈ Finset.range N, ∑ L ∈ L_sub, ∑ a ∈ Finset.Icc 1 M,
        ‖∑ m ∈ Finset.Icc (L + 1) (L + q ^ i), chiPart q χ (q ^ i) (a + m)‖ ^ 2
        ≤ 4 * K₂ * (H₁ : ℝ) * (M : ℝ) := by
    have hper_i : ∀ i ∈ Finset.range N,
        ∑ L ∈ L_sub, ∑ a ∈ Finset.Icc 1 M,
          ‖∑ m ∈ Finset.Icc (L + 1) (L + q ^ i), chiPart q χ (q ^ i) (a + m)‖ ^ 2 ≤
        4 * ∑ L ∈ Finset.Icc (H₁ + 1) (2 * H₁), ∑ a ∈ Finset.Icc 1 M,
          ‖∑ m ∈ Finset.Icc 1 L, chiPart q χ (q ^ i) (a + m)‖ ^ 2 := by
      intro i hi
      rw [Finset.mem_range] at hi
      have hqi_half : q ^ i ≤ H₁ / 2 := by
        have : q ^ i ≤ q ^ N := Nat.pow_le_pow_right (by omega) hi.le
        omega
      have hstep : ∀ L ∈ L_sub, ∀ a ∈ Finset.Icc 1 M,
          ‖∑ m ∈ Finset.Icc (L + 1) (L + q ^ i), chiPart q χ (q ^ i) (a + m)‖ ^ 2 ≤
            2 * ‖∑ m ∈ Finset.Icc 1 (L + q ^ i), chiPart q χ (q ^ i) (a + m)‖ ^ 2 +
            2 * ‖∑ m ∈ Finset.Icc 1 L, chiPart q χ (q ^ i) (a + m)‖ ^ 2 := by
        intro L _ a _
        have hunion : Finset.Icc 1 (L + q ^ i) = Finset.Icc 1 L ∪ Finset.Icc (L + 1) (L + q ^ i) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hdisj : Disjoint (Finset.Icc 1 L) (Finset.Icc (L + 1) (L + q ^ i)) := by
          rw [Finset.disjoint_left]; intro m h1 h2; rw [Finset.mem_Icc] at h1 h2; omega
        have hsum_eq := Finset.sum_union hdisj (f := fun m => chiPart q χ (q ^ i) (a + m))
        rw [← hunion] at hsum_eq
        have hdiff : ∑ m ∈ Finset.Icc (L + 1) (L + q ^ i), chiPart q χ (q ^ i) (a + m) =
            (∑ m ∈ Finset.Icc 1 (L + q ^ i), chiPart q χ (q ^ i) (a + m)) -
            (∑ m ∈ Finset.Icc 1 L, chiPart q χ (q ^ i) (a + m)) :=
          eq_sub_of_add_eq' hsum_eq.symm
        rw [hdiff]
        exact norm_sq_sub_le _ _
      have h1 : ∑ L ∈ L_sub, ∑ a ∈ Finset.Icc 1 M,
            ‖∑ m ∈ Finset.Icc (L + 1) (L + q ^ i), chiPart q χ (q ^ i) (a + m)‖ ^ 2 ≤
          2 * (∑ L ∈ L_sub, ∑ a ∈ Finset.Icc 1 M,
                ‖∑ m ∈ Finset.Icc 1 (L + q ^ i), chiPart q χ (q ^ i) (a + m)‖ ^ 2) +
          2 * (∑ L ∈ L_sub, ∑ a ∈ Finset.Icc 1 M,
                ‖∑ m ∈ Finset.Icc 1 L, chiPart q χ (q ^ i) (a + m)‖ ^ 2) := by
        calc ∑ L ∈ L_sub, ∑ a ∈ Finset.Icc 1 M,
              ‖∑ m ∈ Finset.Icc (L + 1) (L + q ^ i), chiPart q χ (q ^ i) (a + m)‖ ^ 2
            ≤ ∑ L ∈ L_sub, ∑ a ∈ Finset.Icc 1 M,
                (2 * ‖∑ m ∈ Finset.Icc 1 (L + q ^ i), chiPart q χ (q ^ i) (a + m)‖ ^ 2 +
                 2 * ‖∑ m ∈ Finset.Icc 1 L, chiPart q χ (q ^ i) (a + m)‖ ^ 2) :=
              Finset.sum_le_sum fun L hL => Finset.sum_le_sum fun a ha => hstep L hL a ha
          _ = _ := by
              simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have hsub1 : ∑ L ∈ L_sub, ∑ a ∈ Finset.Icc 1 M,
            ‖∑ m ∈ Finset.Icc 1 (L + q ^ i), chiPart q χ (q ^ i) (a + m)‖ ^ 2 ≤
          ∑ L' ∈ Finset.Icc (H₁ + 1) (2 * H₁), ∑ a ∈ Finset.Icc 1 M,
            ‖∑ m ∈ Finset.Icc 1 L', chiPart q χ (q ^ i) (a + m)‖ ^ 2 := by
        have himg : ∑ L ∈ L_sub, ∑ a ∈ Finset.Icc 1 M,
              ‖∑ m ∈ Finset.Icc 1 (L + q ^ i), chiPart q χ (q ^ i) (a + m)‖ ^ 2 =
            ∑ L' ∈ L_sub.image (fun L => L + q ^ i), ∑ a ∈ Finset.Icc 1 M,
              ‖∑ m ∈ Finset.Icc 1 L', chiPart q χ (q ^ i) (a + m)‖ ^ 2 := by
          rw [Finset.sum_image]
          intro x _ y _ hxy; omega
        rw [himg]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        intro L' hL'
        obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hL'
        rw [Finset.mem_Icc] at hL ⊢
        omega
      have hsub2 : ∑ L ∈ L_sub, ∑ a ∈ Finset.Icc 1 M,
            ‖∑ m ∈ Finset.Icc 1 L, chiPart q χ (q ^ i) (a + m)‖ ^ 2 ≤
          ∑ L' ∈ Finset.Icc (H₁ + 1) (2 * H₁), ∑ a ∈ Finset.Icc 1 M,
            ‖∑ m ∈ Finset.Icc 1 L', chiPart q χ (q ^ i) (a + m)‖ ^ 2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        intro L hL
        rw [Finset.mem_Icc] at hL ⊢
        omega
      linarith
    calc ∑ i ∈ Finset.range N, ∑ L ∈ L_sub, ∑ a ∈ Finset.Icc 1 M,
          ‖∑ m ∈ Finset.Icc (L + 1) (L + q ^ i), chiPart q χ (q ^ i) (a + m)‖ ^ 2
        ≤ ∑ i ∈ Finset.range N, 4 * ∑ L ∈ Finset.Icc (H₁ + 1) (2 * H₁), ∑ a ∈ Finset.Icc 1 M,
            ‖∑ m ∈ Finset.Icc 1 L, chiPart q χ (q ^ i) (a + m)‖ ^ 2 := Finset.sum_le_sum hper_i
      _ = 4 * ∑ i ∈ Finset.range N, ∑ L ∈ Finset.Icc (H₁ + 1) (2 * H₁), ∑ a ∈ Finset.Icc 1 M,
            ‖∑ m ∈ Finset.Icc 1 L, chiPart q χ (q ^ i) (a + m)‖ ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ 4 * (K₂ * (H₁ : ℝ) * (M : ℝ)) := mul_le_mul_of_nonneg_left hdiag_bound (by norm_num)
      _ = 4 * K₂ * (H₁ : ℝ) * (M : ℝ) := by ring
  -- Evaluate LHS exactly using `sum_diag_block_eq`
  have hdiff_lower :
      (N : ℝ) * ((H₁ : ℝ) / 3) * ((M : ℝ) / (q : ℝ)) ≤
        ∑ i ∈ Finset.range N, ∑ L ∈ L_sub, ∑ a ∈ Finset.Icc 1 M,
          ‖∑ m ∈ Finset.Icc (L + 1) (L + q ^ i), chiPart q χ (q ^ i) (a + m)‖ ^ 2 := by
    have heq : ∀ i ∈ Finset.range N, ∀ L ∈ L_sub,
        ∑ a ∈ Finset.Icc 1 M,
          ‖∑ m ∈ Finset.Icc (L + 1) (L + q ^ i), chiPart q χ (q ^ i) (a + m)‖ ^ 2 =
        ((M / q : ℕ) : ℝ) * (Nat.totient q : ℝ) := by
      intro i hi L _
      rw [Finset.mem_range] at hi
      have hqile : q ^ (i + 1) ≤ H₁ * q := by
        have : q ^ i ≤ q ^ N := Nat.pow_le_pow_right (by omega) hi.le
        rw [pow_succ]; nlinarith
      exact sum_diag_block_eq χ (hqi_dvd i hqile) L
    have hsum_eq : ∑ i ∈ Finset.range N, ∑ L ∈ L_sub, ∑ a ∈ Finset.Icc 1 M,
          ‖∑ m ∈ Finset.Icc (L + 1) (L + q ^ i), chiPart q χ (q ^ i) (a + m)‖ ^ 2 =
        (N : ℝ) * (L_sub.card : ℝ) * (((M / q : ℕ) : ℝ) * (Nat.totient q : ℝ)) := by
      rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun L hL => heq i hi L hL]
      simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    rw [hsum_eq]
    have hLsub : (H₁ : ℝ) / 3 ≤ (L_sub.card : ℝ) := by
      have hc : L_sub.card = H₁ / 2 := by rw [Nat.card_Icc]; omega
      rw [hc]
      have hnat : H₁ ≤ 3 * (H₁ / 2) := by omega
      have hR : (H₁ : ℝ) ≤ 3 * ((H₁ / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hMq_eq : ((M / q : ℕ) : ℝ) = (M : ℝ) / (q : ℝ) := by
      rw [eq_div_iff hqR.ne']
      exact_mod_cast Nat.div_mul_cancel hqM
    have hphi : (1 : ℝ) ≤ (Nat.totient q : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < q)
    have hMq_phi : (M : ℝ) / (q : ℝ) ≤ ((M / q : ℕ) : ℝ) * (Nat.totient q : ℝ) := by
      rw [hMq_eq]
      nlinarith [div_nonneg hMpos.le hqR.le]
    have h1 : (N : ℝ) * ((H₁ : ℝ) / 3) ≤ (N : ℝ) * (L_sub.card : ℝ) :=
      mul_le_mul_of_nonneg_left hLsub (Nat.cast_nonneg N)
    exact mul_le_mul h1 hMq_phi (div_nonneg hMpos.le hqR.le)
      (mul_nonneg (Nat.cast_nonneg N) (Nat.cast_nonneg _))
  -- Final contradiction with choice of `N`
  have hineq : (N : ℝ) * ((H₁ : ℝ) / 3) * ((M : ℝ) / (q : ℝ)) ≤ 4 * K₂ * (H₁ : ℝ) * (M : ℝ) :=
    hdiff_lower.trans hdiff_upper
  have hN_le : (N : ℝ) ≤ 12 * (q : ℝ) * K₂ := by
    have hHM : 0 < (H₁ : ℝ) * (M : ℝ) := mul_pos hH₁_Rpos hMpos
    have h1 : ((N : ℝ) / (3 * (q : ℝ))) * ((H₁ : ℝ) * (M : ℝ)) ≤
        (4 * K₂) * ((H₁ : ℝ) * (M : ℝ)) := by
      have : ((N : ℝ) / (3 * (q : ℝ))) * ((H₁ : ℝ) * (M : ℝ)) =
          (N : ℝ) * ((H₁ : ℝ) / 3) * ((M : ℝ) / (q : ℝ)) := by field_simp; ring
      rw [this]; linarith
    have h2 : (N : ℝ) / (3 * (q : ℝ)) ≤ 4 * K₂ := le_of_mul_le_mul_right h1 hHM
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 3 * (q : ℝ))] at h2
    linarith
  have hN_gt : 12 * (q : ℝ) * K₂ < (N : ℝ) := by
    have hceil : 12 * (q : ℝ) * K₂ ≤ (Nat.ceil (12 * (q : ℝ) * K₂) : ℝ) := Nat.le_ceil _
    have hNcast : (N : ℝ) = (Nat.ceil (12 * (q : ℝ) * K₂) : ℝ) + 1 := by
      dsimp only [N, K₂]; push_cast; rfl
    linarith
  linarith

end ErdosDiscrepancy.Impl.BorweinChoiCoons.Diagonal
