import ErdosDiscrepancy.Specs.VKReduction

noncomputable section

open scoped BigOperators
open Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-! ### Elementary fibre-counting identities -/

private lemma vk_tupleCount_not_mem (k r M : ℕ) (c : Fin k → ℤ)
    (hc : c ∉ VKPowerImage k r M) : VKTupleCount k r M c = 0 := by
  classical
  unfold VKTupleCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro a _ ha
  exact hc (by
    have hmem : VKPowerVec k r M a ∈ VKPowerImage k r M :=
      Finset.mem_image_of_mem _ (Finset.mem_univ a)
    rwa [ha] at hmem)

private lemma vk_sum_tupleCount (k r M : ℕ) :
    ∑ c ∈ VKPowerImage k r M, VKTupleCount k r M c = M ^ r := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin r → Fin M)))
    (t := VKPowerImage k r M)
    (f := VKPowerVec k r M)
    (fun a _ => Finset.mem_image_of_mem _ (Finset.mem_univ a))
  calc
    ∑ c ∈ VKPowerImage k r M, VKTupleCount k r M c
        = ∑ c ∈ VKPowerImage k r M,
            (Finset.univ.filter (fun a : Fin r → Fin M =>
              VKPowerVec k r M a = c)).card := rfl
    _ = (Finset.univ : Finset (Fin r → Fin M)).card := by
        rw [h]
    _ = M ^ r := by
        simp [Fintype.card_fun]

private lemma vk_PowerVec_eq_iff (k r M : ℕ) (x y : Fin r → Fin M) :
    VKPowerVec k r M x = VKPowerVec k r M y ↔
      ∀ j : Fin k, ∑ i : Fin r, ((x i).val + 1) ^ (j.val + 1) =
                   ∑ i : Fin r, ((y i).val + 1) ^ (j.val + 1) := by
  constructor
  · intro h j
    have hj := congrFun h j
    simp only [VKPowerVec] at hj
    apply Nat.cast_injective (R := ℤ)
    simpa using hj
  · intro h
    funext j
    simp only [VKPowerVec]
    have hj := congrArg (fun n : ℕ => (n : ℤ)) (h j)
    simpa using hj

private lemma vk_sum_tupleCount_sq (k r M : ℕ) :
    ∑ c ∈ VKPowerImage k r M, VKTupleCount k r M c ^ 2 = VKCompleteCount r k M := by
  classical
  let S : Finset (Fin k → ℤ) := VKPowerImage k r M
  have hcard : VKCompleteCount r k M =
      (Finset.univ.filter (fun xy : (Fin r → Fin M) × (Fin r → Fin M) =>
        VKPowerVec k r M xy.1 = VKPowerVec k r M xy.2)).card := by
    rw [VKCompleteCount, Fintype.card_subtype]
    congr 1
    ext xy
    simp [vk_PowerVec_eq_iff]
  rw [hcard]
  have hsplit : (Finset.univ.filter (fun xy : (Fin r → Fin M) × (Fin r → Fin M) =>
        VKPowerVec k r M xy.1 = VKPowerVec k r M xy.2)).card =
      ∑ y : Fin r → Fin M, VKTupleCount k r M (VKPowerVec k r M y) := by
    rw [Finset.card_filter]
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [VKTupleCount, Finset.card_filter]
  rw [hsplit]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := VKPowerVec k r M) (t := S)
    (fun y _ => Finset.mem_image_of_mem _ (Finset.mem_univ y))]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hconst : ∑ y ∈ Finset.univ.filter (fun u : Fin r → Fin M => VKPowerVec k r M u = v),
      VKTupleCount k r M (VKPowerVec k r M y) =
      ∑ _y ∈ Finset.univ.filter (fun u : Fin r → Fin M => VKPowerVec k r M u = v),
      VKTupleCount k r M v := by
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [(Finset.mem_filter.mp hy).2]
  rw [hconst, Finset.sum_const, smul_eq_mul, sq]
  rfl

/-! ### Positivity of the weight -/

private lemma vk_weight_pos {N M1 M2 t : ℝ} {r s j : ℕ}
    (hN : 1 ≤ N) (hM1 : 1 ≤ M1) (hM2 : 1 ≤ M2) (ht : 1 ≤ t)
    (hs : 2 ≤ s) (hj : 1 ≤ j) : 0 < VKWeight N M1 M2 t r s j := by
  have hNpos : (0 : ℝ) < N := by linarith
  have hM2pos : (0 : ℝ) < M2 := by linarith
  have htpos : (0 : ℝ) < t := by linarith
  have hspos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  have hfloor1 : 1 ≤ ⌊M1⌋₊ := Nat.le_floor (by exact_mod_cast hM1)
  have hfloorpos : (0 : ℝ) < (⌊M1⌋₊ : ℝ) := by exact_mod_cast (by omega : 0 < ⌊M1⌋₊)
  have hNpow : 0 < N ^ j := pow_pos hNpos j
  have hM2pow : 0 < M2 ^ j := pow_pos hM2pos j
  have hfloorpow : 0 < (⌊M1⌋₊ : ℝ) ^ j := pow_pos hfloorpos j
  have h2Npow : 0 < (2 * N) ^ j := pow_pos (by linarith) j
  have hmin1 : 0 < 2 * (s : ℝ) * M2 ^ j := by positivity
  have hterm1 : 0 ≤ 2 * (s : ℝ) * M2 ^ j / ((r : ℝ) * (⌊M1⌋₊ : ℝ) ^ j) := by
    apply div_nonneg
    · positivity
    · exact mul_nonneg (Nat.cast_nonneg r) (le_of_lt hfloorpow)
  have hterm2 : 0 < (s : ℝ) * t * M2 ^ j / (Real.pi * (j : ℝ) * N ^ j) := by
    apply div_pos
    · positivity
    · positivity
  have hterm3 : 0 ≤
      4 * Real.pi * (j : ℝ) * (2 * N) ^ j / ((r : ℝ) * t * (⌊M1⌋₊ : ℝ) ^ j) := by
    apply div_nonneg
    · positivity
    · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg r) (le_of_lt htpos))
        (le_of_lt hfloorpow)
  have hmin2 : 0 <
      2 * (s : ℝ) * M2 ^ j / ((r : ℝ) * (⌊M1⌋₊ : ℝ) ^ j)
        + (s : ℝ) * t * M2 ^ j / (Real.pi * (j : ℝ) * N ^ j)
        + 4 * Real.pi * (j : ℝ) * (2 * N) ^ j / ((r : ℝ) * t * (⌊M1⌋₊ : ℝ) ^ j) + 2 := by
    linarith
  unfold VKWeight
  exact lt_min hmin1 hmin2

/-! ### Algebra of `rpow` and `zpow` -/

private lemma vk_mul_rpow_four {x1 x2 x3 x4 z : ℝ}
    (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) (h4 : 0 ≤ x4) :
    (x1 * x2 * x3 * x4) ^ z = x1 ^ z * x2 ^ z * x3 ^ z * x4 ^ z := by
  rw [show x1 * x2 * x3 * x4 = (x1 * x2) * (x3 * x4) by ring,
    Real.mul_rpow (mul_nonneg h1 h2) (mul_nonneg h3 h4),
    Real.mul_rpow h1 h2, Real.mul_rpow h3 h4]
  ring

private lemma vk_div_mul_four {N M C x1 x2 x3 x4 : ℝ}
    (hM : M ≠ 0) (hC : C ≠ 0) :
    N / (M * C) * (x1 * x2 * x3 * x4) =
      N * (x1 / C) * (x2 / M) * x3 * x4 := by
  field_simp [hM, hC]
  ring

private lemma vk_r_rearrange {N A B X Y Z J : ℝ} :
    N * (A / B) * (X * Y * Z * J) = N * (A * Y) * X * Z * J / B := by
  ring

private lemma vk_nat_pow_rpow_eq (x : ℝ) (n : ℕ) (z : ℝ) (hx : 0 ≤ x) :
    (x ^ n) ^ z = x ^ ((n : ℝ) * z) := by
  rw [← Real.rpow_natCast x n]
  exact (Real.rpow_mul hx (n : ℝ) z).symm

private lemma vk_rpow_factor (N k r s M C : ℕ) (M2 Jr Js W : ℝ)
    (hN : 1 ≤ N) (hM : 1 ≤ M) (hC : 1 ≤ C) (hr : 2 ≤ r) (hs : 2 ≤ s)
    (hM2 : 1 ≤ M2) (hJr : 0 ≤ Jr) (hJs : 0 ≤ Js) (hW : 0 ≤ W) :
    (N : ℝ) / ((M : ℝ) * (C : ℝ)) *
        ((C : ℝ) ^ (2 * s * (r - 1)) * (M : ℝ) ^ (2 * r * (s - 1)) * Jr *
          ((5 * (r : ℝ)) ^ k * (M : ℝ) ^ (k * (k + 1) / 2) * Js * W)) ^
            ((1 : ℝ) / (2 * (r : ℝ) * (s : ℝ)))
      = (N : ℝ) * (M2 / (C : ℝ)) ^ ((1 : ℝ) / (r : ℝ)) *
          ((5 * (r : ℝ)) ^ k * M2 ^ (-(2 * s : ℤ)) *
            ((M : ℝ) ^ (-(2 * r : ℤ) + ((k * (k + 1) / 2 : ℕ) : ℤ))) *
            Jr * Js * W) ^ ((1 : ℝ) / (2 * (r : ℝ) * (s : ℝ))) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hCpos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (by omega : 0 < C)
  have hM2pos : (0 : ℝ) < M2 := by linarith
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hspos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  set e : ℝ := (1 : ℝ) / (2 * (r : ℝ) * (s : ℝ)) with he
  set er : ℝ := (1 : ℝ) / (r : ℝ) with her
  set h : ℕ := k * (k + 1) / 2 with hh
  set a : ℝ := (5 * (r : ℝ)) ^ k with ha
  set J : ℝ := Jr * Js * W with hJ
  have hapos : 0 < a := by rw [ha]; positivity
  have hJnonneg : 0 ≤ J := by rw [hJ]; positivity
  -- base factorization on the left
  have hbaseL :
      (C : ℝ) ^ (2 * s * (r - 1)) * (M : ℝ) ^ (2 * r * (s - 1)) * Jr *
        (a * (M : ℝ) ^ h * Js * W)
      = (C : ℝ) ^ (2 * s * (r - 1)) * (M : ℝ) ^ (2 * r * (s - 1) + h) * a * J := by
    rw [hJ, pow_add]
    ac_rfl
  -- rewrite the integer powers in the right-hand side as real powers
  have hM2zpow : M2 ^ (-(2 * s : ℤ)) = M2 ^ (-(2 * (s : ℝ))) := by
    rw [← Real.rpow_intCast M2 (-(2 * s : ℤ))]
    congr 1
    push_cast
    ring
  have hMzpow :
      (M : ℝ) ^ (-(2 * r : ℤ) + (h : ℤ)) = (M : ℝ) ^ (-(2 * (r : ℝ)) + (h : ℝ)) := by
    rw [← Real.rpow_intCast (M : ℝ) (-(2 * r : ℤ) + (h : ℤ))]
    congr 1
    push_cast
    ring
  have hbaseR :
      a * M2 ^ (-(2 * (s : ℝ))) * (M : ℝ) ^ (-(2 * (r : ℝ)) + (h : ℝ)) * Jr * Js * W
      = a * M2 ^ (-(2 * (s : ℝ))) * (M : ℝ) ^ (-(2 * (r : ℝ)) + (h : ℝ)) * J := by
    rw [hJ]
    ac_rfl
  -- exponent arithmetic on the right
  have hrm2e : (-(2 * (s : ℝ))) * e = -er := by
    rw [he, her]
    have hr0 : (r : ℝ) ≠ 0 := ne_of_gt hrpos
    have hs0 : (s : ℝ) ≠ 0 := ne_of_gt hspos
    field_simp [hr0, hs0]
    ring
  have hrme : (-(2 * (r : ℝ)) + (h : ℝ)) * e =
      -(1 / (s : ℝ)) + (h : ℝ) * e := by
    rw [he]
    have hr0 : (r : ℝ) ≠ 0 := ne_of_gt hrpos
    have hs0 : (s : ℝ) ≠ 0 := ne_of_gt hspos
    field_simp [hr0, hs0]
    ring
  have hM2prod : M2 ^ er * M2 ^ (-er) = 1 := by
    rw [← Real.rpow_add hM2pos er (-er)]
    simp
  have hL :
      (N : ℝ) / ((M : ℝ) * (C : ℝ)) *
          ((C : ℝ) ^ (2 * s * (r - 1)) * (M : ℝ) ^ (2 * r * (s - 1)) * Jr *
            (a * (M : ℝ) ^ h * Js * W)) ^ e
        = (N : ℝ) * (C : ℝ) ^ (-er) *
            (M : ℝ) ^ (-(1 / (s : ℝ)) + (h : ℝ) * e) * a ^ e * J ^ e := by
    rw [hbaseL]
    rw [vk_mul_rpow_four (pow_nonneg (le_of_lt hCpos) _)
      (pow_nonneg (le_of_lt hMpos) _) (le_of_lt hapos) hJnonneg]
    rw [vk_nat_pow_rpow_eq (C : ℝ) (2 * s * (r - 1)) e (le_of_lt hCpos),
        vk_nat_pow_rpow_eq (M : ℝ) (2 * r * (s - 1) + h) e (le_of_lt hMpos)]
    set ec : ℝ := ((2 * s * (r - 1) : ℕ) : ℝ) * e with hec
    set em : ℝ := ((2 * r * (s - 1) + h : ℕ) : ℝ) * e with hem
    rw [vk_div_mul_four (M := (M : ℝ)) (C := (C : ℝ)) (ne_of_gt hMpos) (ne_of_gt hCpos)]
    have hCdiv : (C : ℝ) ^ ec / (C : ℝ) = (C : ℝ) ^ (ec - 1) := by
      calc
        (C : ℝ) ^ ec / (C : ℝ) = (C : ℝ) ^ ec / (C : ℝ) ^ (1 : ℝ) := by
          rw [Real.rpow_one]
        _ = (C : ℝ) ^ (ec - 1) := (Real.rpow_sub hCpos ec 1).symm
    have hMdiv : (M : ℝ) ^ em / (M : ℝ) = (M : ℝ) ^ (em - 1) := by
      calc
        (M : ℝ) ^ em / (M : ℝ) = (M : ℝ) ^ em / (M : ℝ) ^ (1 : ℝ) := by
          rw [Real.rpow_one]
        _ = (M : ℝ) ^ (em - 1) := (Real.rpow_sub hMpos em 1).symm
    rw [hCdiv, hMdiv]
    have hCe : ec - 1 = -er := by
      rw [hec, he, her]
      have hr1 : 1 ≤ r := by omega
      push_cast
      rw [Nat.cast_sub hr1]
      norm_num
      have hr0 : (r : ℝ) ≠ 0 := ne_of_gt hrpos
      have hs0 : (s : ℝ) ≠ 0 := ne_of_gt hspos
      field_simp [hr0, hs0]
      ring
    have hMe : em - 1 = -(1 / (s : ℝ)) + (h : ℝ) * e := by
      rw [hem, he]
      have hs1 : 1 ≤ s := by omega
      push_cast
      rw [Nat.cast_sub hs1]
      norm_num
      have hr0 : (r : ℝ) ≠ 0 := ne_of_gt hrpos
      have hs0 : (s : ℝ) ≠ 0 := ne_of_gt hspos
      field_simp [hr0, hs0]
      ring
    rw [hCe, hMe]
  have hR :
      (N : ℝ) * (M2 / (C : ℝ)) ^ er *
          (a * M2 ^ (-(2 * s : ℤ)) *
            (M : ℝ) ^ (-(2 * r : ℤ) + (h : ℤ)) * Jr * Js * W) ^ e
        = (N : ℝ) * (C : ℝ) ^ (-er) *
            (M : ℝ) ^ (-(1 / (s : ℝ)) + (h : ℝ) * e) * a ^ e * J ^ e := by
    rw [hM2zpow, hMzpow, hbaseR]
    rw [vk_mul_rpow_four (le_of_lt hapos)
      (Real.rpow_nonneg (le_of_lt hM2pos) _)
      (Real.rpow_nonneg (le_of_lt hMpos) _) hJnonneg]
    rw [← Real.rpow_mul (le_of_lt hM2pos) (-(2 * (s : ℝ))) e,
        ← Real.rpow_mul (le_of_lt hMpos) (-(2 * (r : ℝ)) + (h : ℝ)) e]
    rw [Real.div_rpow (le_of_lt hM2pos) (le_of_lt hCpos) er]
    rw [hrm2e, vk_r_rearrange, hM2prod, hrme]
    rw [div_eq_mul_inv, ← Real.rpow_neg (le_of_lt hCpos) er]
    ring
  rw [hL, hR]

theorem vk_reduction_defs : VKReductionDefsStatement where
  tupleCount_not_mem := vk_tupleCount_not_mem
  sum_tupleCount := vk_sum_tupleCount
  sum_tupleCount_sq := vk_sum_tupleCount_sq
  weight_pos := fun hN hM1 hM2 ht hs hj => vk_weight_pos hN hM1 hM2 ht hs hj
  rpow_factor := vk_rpow_factor

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
