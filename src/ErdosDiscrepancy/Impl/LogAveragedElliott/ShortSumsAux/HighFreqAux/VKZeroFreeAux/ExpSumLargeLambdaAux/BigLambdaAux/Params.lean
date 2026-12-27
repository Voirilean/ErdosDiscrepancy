import ErdosDiscrepancy.Specs.VKBigLambda

noncomputable section
open scoped BigOperators Classical

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

private lemma floor_nat_div_two (A : ℕ) :
    ⌊(A : ℝ) / 2⌋₊ = A / 2 := by
  rw [Nat.floor_eq_iff (by positivity)]
  constructor
  · have hdiv := Nat.div_add_mod A 2
    have hmod : A % 2 < 2 := Nat.mod_lt A (by norm_num)
    have hA : 2 * (A / 2) ≤ A := by omega
    have hAreal : 2 * ((A / 2 : ℕ) : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
    linarith
  · have hdiv := Nat.div_add_mod A 2
    have hmod : A % 2 < 2 := Nat.mod_lt A (by norm_num)
    have hA : A < 2 * (A / 2) + 2 := by omega
    have hAreal : (A : ℝ) < 2 * ((A / 2 : ℕ) : ℝ) + 2 := by exact_mod_cast hA
    linarith

private lemma exp_four_lt_293 : Real.exp 4 < 293 := by
  have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
  rw [h4]
  have hpow : (Real.exp 1) ^ 4 < (3 : ℝ) ^ 4 :=
    pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
  norm_num at hpow ⊢
  linarith

private lemma four_le_log_of_293_le {x : ℝ} (hx : 293 ≤ x) : (4 : ℝ) ≤ Real.log x := by
  calc (4 : ℝ) = Real.log (Real.exp 4) := (Real.log_exp 4).symm
    _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 4) (le_trans exp_four_lt_293.le hx)

private lemma log_eight_lt : Real.log 8 < 21 / 10 := by
  have h : Real.log 8 = 3 * Real.log 2 := by
    have h8 : (8 : ℝ) = 2 ^ 3 := by norm_num
    rw [h8, Real.log_pow]
    norm_num
  have := Real.log_two_lt_d9
  linarith

private lemma four_log_le_sqrt {s : ℝ} (hs : 17 ≤ s) : 4 * Real.log s ≤ s := by
  have hs0 : 0 < s := by linarith
  have hsplit : Real.log s = Real.log 8 + Real.log (s / 8) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    congr 1
    field_simp
  have hdiv : Real.log (s / 8) ≤ s / 8 - 1 := by
    have hpos : 0 < s / 8 := by positivity
    simpa [sub_div] using Real.log_le_sub_one_of_pos hpos
  have hlog8 := log_eight_lt
  linarith

private lemma sqrt_ge_seventeen {x : ℝ} (hx : 293 ≤ x) : (17 : ℝ) ≤ Real.sqrt x := by
  have hx0 : 0 < x := by linarith
  rw [Real.le_sqrt (by norm_num) (le_of_lt hx0)]
  norm_num
  linarith

private lemma eta_frac_lower {x : ℝ} (hx : 293 ≤ x) :
    18 / x ≤ 4 * Real.log x / (5 * Real.sqrt x) := by
  have hx0 : 0 < x := by linarith
  have hs0 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  rw [div_le_div_iff₀ hx0 (by positivity : (0 : ℝ) < 5 * Real.sqrt x)]
  have hlog4 : (4 : ℝ) ≤ Real.log x := four_le_log_of_293_le hx
  have hs17 : (17 : ℝ) ≤ Real.sqrt x := sqrt_ge_seventeen hx
  have hx_eq : x = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt (le_of_lt hx0)).symm
  nlinarith [hlog4, hs17, hx_eq, hs0]

private lemma eta_frac_upper {x : ℝ} (hx : 293 ≤ x) :
    4 * Real.log x / (5 * Real.sqrt x) ≤ 4 / 10 := by
  have hx0 : 0 < x := by linarith
  have hs0 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 5 * Real.sqrt x)]
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt (le_of_lt hx0)
  have hlogx : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [← hsq, Real.log_pow]
    norm_num
  have hs17 : (17 : ℝ) ≤ Real.sqrt x := sqrt_ge_seventeen hx
  have hlog := four_log_le_sqrt hs17
  rw [hlogx]
  have hright : (4 / 10 : ℝ) * (5 * Real.sqrt x) = 2 * Real.sqrt x := by ring
  rw [hright]
  linarith

private lemma k_bounds (lam : ℝ) (hlam : 220 ≤ lam) :
    (9 / 5 : ℝ) * lam ≤ VKBigK lam ∧ (VKBigK lam : ℝ) ≤ (91 / 50 : ℝ) * lam := by
  have hx : lam / (1 - VKBigMu1 - VKBigMu2) + 0.000003 = (20 / 11 : ℝ) * lam + 3 / 1000000 := by
    unfold VKBigMu1 VKBigMu2
    norm_num
    ring
  have hx0 : 0 ≤ (20 / 11 : ℝ) * lam + 3 / 1000000 := by linarith
  have hle := Nat.floor_le (a := lam / (1 - VKBigMu1 - VKBigMu2) + 0.000003) (by rw [hx]; exact hx0)
  have hlt := Nat.lt_floor_add_one (lam / (1 - VKBigMu1 - VKBigMu2) + 0.000003)
  rw [hx] at hle hlt
  unfold VKBigK
  rw [hx]
  constructor <;> linarith

private lemma g_bounds (lam : ℝ) (hlam : 220 ≤ lam) :
    (4 / 3 : ℝ) * lam - 1 / 2 ≤ VKBigG lam ∧ (VKBigG lam : ℝ) ≤ (4 / 3 : ℝ) * lam + 1 / 2 := by
  have hpos : (0 : ℝ) ≤ (4 / 3 : ℝ) * lam + 1 / 2 := by linarith
  have hle := Nat.floor_le (a := (4 / 3 : ℝ) * lam + 1 / 2) hpos
  have hlt := Nat.lt_floor_add_one ((4 / 3 : ℝ) * lam + 1 / 2)
  unfold VKBigG VKBigPhi
  constructor <;> linarith

private lemma h_bounds (lam : ℝ) (hlam : 220 ≤ lam) :
    (5 / 4 : ℝ) * lam - 1 / 2 ≤ VKBigH lam ∧ (VKBigH lam : ℝ) ≤ (5 / 4 : ℝ) * lam + 1 / 2 := by
  have hpos : (0 : ℝ) ≤ (5 / 4 : ℝ) * lam + 1 / 2 := by linarith
  have hle := Nat.floor_le (a := (5 / 4 : ℝ) * lam + 1 / 2) hpos
  have hlt := Nat.lt_floor_add_one ((5 / 4 : ℝ) * lam + 1 / 2)
  unfold VKBigH VKBigGamma
  constructor <;> linarith

private lemma g_ge_293 (lam : ℝ) (hlam : 220 ≤ lam) : 293 ≤ VKBigG lam := by
  have hg := (g_bounds lam hlam).1
  have hreal : (292 : ℝ) < (VKBigG lam : ℝ) := by linarith
  have hnat : (292 : ℕ) < VKBigG lam := by exact_mod_cast hreal
  omega

private lemma h_ge_275 (lam : ℝ) (hlam : 220 ≤ lam) : 275 ≤ VKBigH lam := by
  have hh := (h_bounds lam hlam).1
  have hreal : (274 : ℝ) < (VKBigH lam : ℝ) := by linarith
  have hnat : (274 : ℕ) < VKBigH lam := by exact_mod_cast hreal
  omega

private lemma h_le_g (lam : ℝ) (hlam : 220 ≤ lam) : VKBigH lam ≤ VKBigG lam := by
  have hg := (g_bounds lam hlam).1
  have hh := (h_bounds lam hlam).2
  have hreal : (VKBigH lam : ℝ) ≤ (VKBigG lam : ℝ) := by linarith
  exact_mod_cast hreal

private lemma T_cast (lam : ℝ) (hle : VKBigH lam ≤ VKBigG lam) :
    (VKBigT lam : ℝ) = (VKBigG lam : ℝ) - (VKBigH lam : ℝ) + 1 := by
  unfold VKBigT
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hle]

private lemma T_bounds (lam : ℝ) (hlam : 220 ≤ lam) :
    lam / 12 ≤ (VKBigT lam : ℝ) ∧ (VKBigT lam : ℝ) ≤ lam / 12 + 2 := by
  have hhle := h_le_g lam hlam
  have hg := g_bounds lam hlam
  have hh := h_bounds lam hlam
  have hT := T_cast lam hhle
  constructor <;> linarith

private lemma T_ge_19 (lam : ℝ) (hlam : 220 ≤ lam) : 19 ≤ VKBigT lam := by
  have hT := (T_bounds lam hlam).1
  have hreal : (18 : ℝ) < (VKBigT lam : ℝ) := by linarith
  have hnat : (18 : ℕ) < VKBigT lam := by exact_mod_cast hreal
  omega

private lemma s_eq (lam : ℝ) (hT1 : 1 ≤ VKBigT lam) :
    VKBigS lam = (VKBigH lam * (VKBigT lam - 1)) / 2 + 1 := by
  unfold VKBigS VKBigSigma
  have hsub : (VKBigT lam : ℝ) - 1 = ((VKBigT lam - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hT1]
    norm_num
  rw [hsub]
  have hrew : (1 / 2 : ℝ) * (VKBigH lam : ℝ) * ((VKBigT lam - 1 : ℕ) : ℝ)
      = ((VKBigH lam * (VKBigT lam - 1) : ℕ) : ℝ) / 2 := by
    push_cast
    ring
  rw [hrew]
  rw [floor_nat_div_two]

private lemma s_bounds (lam : ℝ) (hlam : 220 ≤ lam) :
    lam ^ 2 / 22 ≤ (VKBigS lam : ℝ) ∧
      (VKBigS lam : ℝ) ≤ (556 / 10000 : ℝ) * lam ^ 2 := by
  have hTge := T_ge_19 lam hlam
  have hT1 : 1 ≤ VKBigT lam := by omega
  have hTb := T_bounds lam hlam
  have hh := h_bounds lam hlam
  have hS_eq := s_eq lam hT1
  set H : ℝ := (VKBigH lam : ℝ)
  set T : ℝ := (VKBigT lam : ℝ)
  have hHpos : 0 ≤ H := by
    rw [show H = (VKBigH lam : ℝ) from rfl]
    exact_mod_cast (show 0 ≤ VKBigH lam by omega)
  have hTsub_nonneg : 0 ≤ T - 1 := by linarith
  have hHlo : (5 / 4 : ℝ) * lam - 1 / 2 ≤ H := hh.1
  have hHhi : H ≤ (5 / 4 : ℝ) * lam + 1 / 2 := hh.2
  have hTlo : lam / 12 ≤ T := hTb.1
  have hThi : T ≤ lam / 12 + 2 := hTb.2
  have hxlo_nn : 0 ≤ (5 / 4 : ℝ) * lam - 1 / 2 := by linarith
  have hxhi_nn : 0 ≤ (5 / 4 : ℝ) * lam + 1 / 2 := by linarith
  have hB_nn : 0 ≤ lam / 12 - 1 := by linarith
  have hC_nn : 0 ≤ lam / 12 + 1 := by linarith
  have hprod_lo : ((5 / 4 : ℝ) * lam - 1 / 2) * (lam / 12 - 1) ≤ H * (T - 1) := by
    apply mul_le_mul hHlo (by linarith) hB_nn (by linarith)
  have hprod_hi : H * (T - 1) ≤ ((5 / 4 : ℝ) * lam + 1 / 2) * (lam / 12 + 1) := by
    apply mul_le_mul hHhi (by linarith) hTsub_nonneg (by linarith)
  let x : ℝ := (1 / 2 : ℝ) * (VKBigH lam : ℝ) * ((VKBigT lam : ℝ) - 1)
  have hx0 : 0 ≤ x := by
    dsimp [x]
    apply mul_nonneg
    · apply mul_nonneg (by norm_num) (by exact_mod_cast (show 0 ≤ VKBigH lam by omega))
    · linarith
  have hfloorle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
  have hfloorlt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  have hS_cast : (VKBigS lam : ℝ) = (⌊x⌋₊ : ℝ) + 1 := by
    unfold VKBigS VKBigSigma
    simp only [Nat.cast_add, Nat.cast_one]
    rfl
  have hx_eq : x = H * (T - 1) / 2 := by
    dsimp [x, H, T]
    ring
  have hpoly_lo : lam ^ 2 / 22 ≤ ((5 / 4 : ℝ) * lam - 1 / 2) * (lam / 12 - 1) / 2 := by
    have hfac : ((5 / 4 : ℝ) * lam - 1 / 2) * (lam / 12 - 1) / 2 - lam ^ 2 / 22
        = (lam - 220) * ((7 / 1056 : ℝ) * lam + 13 / 16) + 179 := by ring
    have hnn : 0 ≤ (lam - 220) * ((7 / 1056 : ℝ) * lam + 13 / 16) := by
      apply mul_nonneg (by linarith) (by linarith)
    linarith
  have hpoly_hi :
      ((5 / 4 : ℝ) * lam + 1 / 2) * (lam / 12 + 1) / 2 + 1 ≤ (556 / 10000 : ℝ) * lam ^ 2 := by
    have hfac : (556 / 10000 : ℝ) * lam ^ 2 -
        (((5 / 4 : ℝ) * lam + 1 / 2) * (lam / 12 + 1) / 2 + 1)
        = (lam - 220) * ((211 / 60000 : ℝ) * lam + 767 / 6000) + 4031 / 150 := by ring
    have hnn : 0 ≤ (lam - 220) * ((211 / 60000 : ℝ) * lam + 767 / 6000) := by
      apply mul_nonneg (by linarith) (by linarith)
    linarith
  have hSlower : lam ^ 2 / 22 ≤ (VKBigS lam : ℝ) := by
    linarith [hprod_lo, hpoly_lo, hfloorlt, hx_eq, hS_cast]
  have hSupper : (VKBigS lam : ℝ) ≤ (556 / 10000 : ℝ) * lam ^ 2 := by
    linarith [hprod_hi, hpoly_hi, hfloorle, hx_eq, hS_cast]
  exact ⟨hSlower, hSupper⟩

private lemma k_ge_129 (lam : ℝ) (hlam : 220 ≤ lam) : 129 ≤ VKBigK lam := by
  have hk := (k_bounds lam hlam).1
  have hreal : (129 : ℝ) ≤ (VKBigK lam : ℝ) := by linarith
  exact_mod_cast hreal

private lemma g_le_k (lam : ℝ) (hlam : 220 ≤ lam) : VKBigG lam ≤ VKBigK lam := by
  have hg := (g_bounds lam hlam).2
  have hk := (k_bounds lam hlam).1
  have hreal : (VKBigG lam : ℝ) ≤ (VKBigK lam : ℝ) := by linarith
  exact_mod_cast hreal

private lemma lam_le_h (lam : ℝ) (hlam : 220 ≤ lam) : lam ≤ (VKBigH lam : ℝ) := by
  have hh := (h_bounds lam hlam).1
  linarith

private lemma h_add_two_le_g (lam : ℝ) (hlam : 220 ≤ lam) : VKBigH lam + 2 ≤ VKBigG lam := by
  have hg := (g_bounds lam hlam).1
  have hh := (h_bounds lam hlam).2
  have hreal : (VKBigH lam : ℝ) + 2 < (VKBigG lam : ℝ) := by linarith
  have hnat : VKBigH lam + 2 < VKBigG lam := by exact_mod_cast hreal
  omega

private lemma nine_g_le_ten_h (lam : ℝ) (hlam : 220 ≤ lam) :
    9 * VKBigG lam ≤ 10 * VKBigH lam := by
  have hg := (g_bounds lam hlam).2
  have hh := (h_bounds lam hlam).1
  have hreal : (9 : ℝ) * (VKBigG lam : ℝ) ≤ 10 * (VKBigH lam : ℝ) := by linarith
  have hreal' : ((9 * VKBigG lam : ℕ) : ℝ) ≤ ((10 * VKBigH lam : ℕ) : ℝ) := by
    push_cast
    exact hreal
  exact_mod_cast hreal'

private lemma T_add_h (lam : ℝ) (hlam : 220 ≤ lam) :
    VKBigT lam + VKBigH lam = VKBigG lam + 1 := by
  have hle := h_le_g lam hlam
  unfold VKBigT
  omega

private lemma two_T_le_s (lam : ℝ) (hlam : 220 ≤ lam) :
    2 * VKBigT lam ≤ VKBigS lam := by
  have hS := (s_bounds lam hlam).1
  have hT := (T_bounds lam hlam).2
  have hreal : ((2 * VKBigT lam : ℕ) : ℝ) ≤ (VKBigS lam : ℝ) := by
    push_cast
    have hmul : 220 * lam ≤ lam ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hlam) (by linarith : (0 : ℝ) ≤ lam)]
    have hq : 2 * (lam / 12 + 2) ≤ lam ^ 2 / 22 := by linarith
    linarith
  exact_mod_cast hreal

private lemma half_floor_ge (n : ℕ) : ((n : ℝ) - 1) / 2 ≤ (n / 2 : ℕ) := by
  have hdiv := Nat.div_add_mod n 2
  have hmod : n % 2 < 2 := Nat.mod_lt n (by norm_num)
  have hA : n ≤ 2 * (n / 2) + 1 := by omega
  have hAreal : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hA
  linarith

private lemma s_ge_2 (lam : ℝ) (hlam : 220 ≤ lam) : 2 ≤ VKBigS lam := by
  have hS := (s_bounds lam hlam).1
  have hreal : (2 : ℝ) ≤ (VKBigS lam : ℝ) := by
    have hmul : 220 * lam ≤ lam ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hlam) (by linarith : (0 : ℝ) ≤ lam)]
    linarith
  exact_mod_cast hreal

private lemma sq_le_two_pow (n : ℕ) (hn : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
      have hstep : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
      calc (k + 1) ^ 2 ≤ 2 * k ^ 2 := hstep
        _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (k + 1) := by ring

private lemma s_le_two_pow (lam : ℝ) (hlam : 220 ≤ lam) :
    (VKBigS lam : ℝ) ≤ (2 : ℝ) ^ VKBigG lam := by
  have hS := (s_bounds lam hlam).2
  have hg := (g_bounds lam hlam).1
  have hGnn : 0 ≤ (VKBigG lam : ℝ) := by exact_mod_cast Nat.zero_le _
  have hlam_nn : 0 ≤ lam := by linarith
  have hGge : lam ≤ (VKBigG lam : ℝ) := by linarith
  have hlam2 : lam ^ 2 ≤ (VKBigG lam : ℝ) ^ 2 := by nlinarith
  have hcoef : (556 / 10000 : ℝ) * lam ^ 2 ≤ lam ^ 2 := by
    nlinarith [sq_nonneg lam]
  have hSsub : (VKBigS lam : ℝ) ≤ (VKBigG lam : ℝ) ^ 2 := by linarith
  have hg4 : 4 ≤ VKBigG lam := by have := g_ge_293 lam hlam; omega
  have hnat := sq_le_two_pow (VKBigG lam) hg4
  have hreal_pow : ((VKBigG lam : ℝ) ^ 2) ≤ (2 : ℝ) ^ VKBigG lam := by
    exact_mod_cast hnat
  linarith

private lemma D_g_sq_le (lam : ℝ) (hlam : 220 ≤ lam) :
    VKBigD * (VKBigG lam : ℝ) ^ 2 ≤ 60 * lam ^ 2 := by
  have hg := (g_bounds lam hlam).2
  have hGnn : 0 ≤ (VKBigG lam : ℝ) := by exact_mod_cast Nat.zero_le _
  have hGle : (VKBigG lam : ℝ) ≤ (7 / 5 : ℝ) * lam := by linarith
  have hsq : (VKBigG lam : ℝ) ^ 2 ≤ 2 * lam ^ 2 := by nlinarith
  unfold VKBigD
  linarith

private lemma hmu_facts : 0 < VKBigMu1 ∧ 0 < VKBigMu2 ∧ VKBigMu2 < VKBigMu1 ∧ VKBigMu1 < 1 := by
  unfold VKBigMu1 VKBigMu2
  norm_num

private lemma T_plus_two_le_h (lam : ℝ) (hlam : 220 ≤ lam) :
    (VKBigT lam : ℝ) + 2 ≤ (VKBigH lam : ℝ) := by
  have hT := (T_bounds lam hlam).2
  have hh := (h_bounds lam hlam).1
  linarith

private lemma s_le_half_T (lam : ℝ) (hlam : 220 ≤ lam) :
    VKBigS lam ≤ (VKBigH lam / 2) * VKBigT lam := by
  have hTge := T_ge_19 lam hlam
  have hT1 : 1 ≤ VKBigT lam := by omega
  have hTH := T_plus_two_le_h lam hlam
  have hTnn : 0 ≤ (VKBigT lam : ℝ) := by exact_mod_cast Nat.zero_le _
  have hT1R : (1 : ℝ) ≤ (VKBigT lam : ℝ) := by exact_mod_cast hT1
  let x : ℝ := (1 / 2 : ℝ) * (VKBigH lam : ℝ) * ((VKBigT lam : ℝ) - 1)
  have hx0 : 0 ≤ x := by
    dsimp [x]
    apply mul_nonneg
    · apply mul_nonneg (by norm_num) (by exact_mod_cast (show 0 ≤ VKBigH lam by omega))
    · linarith
  have hfloorle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
  have hS_cast : (VKBigS lam : ℝ) = (⌊x⌋₊ : ℝ) + 1 := by
    unfold VKBigS VKBigSigma
    simp only [Nat.cast_add, Nat.cast_one]
    rfl
  have hx_eq : x = (VKBigH lam : ℝ) * ((VKBigT lam : ℝ) - 1) / 2 := by
    dsimp [x]
    ring
  have hstep : x + 1 ≤ ((VKBigH lam : ℝ) - 1) / 2 * (VKBigT lam : ℝ) := by
    rw [hx_eq]
    nlinarith [hTH]
  have hhalf := half_floor_ge (VKBigH lam)
  have hstep2 : ((VKBigH lam : ℝ) - 1) / 2 * (VKBigT lam : ℝ) ≤
      ((VKBigH lam / 2 : ℕ) : ℝ) * (VKBigT lam : ℝ) :=
    mul_le_mul_of_nonneg_right hhalf hTnn
  have hcast : (VKBigS lam : ℝ) ≤ ((VKBigH lam / 2) * VKBigT lam : ℕ) := by
    push_cast
    linarith
  exact_mod_cast hcast

private lemma eta_G_pos (lam : ℝ) (hlam : 220 ≤ lam) : (0 : ℝ) < (VKBigG lam : ℝ) := by
  have hg := g_ge_293 lam hlam
  exact_mod_cast (show 0 < VKBigG lam by omega)

private lemma eta_G_ge_293 (lam : ℝ) (hlam : 220 ≤ lam) : (293 : ℝ) ≤ (VKBigG lam : ℝ) := by
  have hg := g_ge_293 lam hlam
  exact_mod_cast hg

private lemma eta_pow_eq (lam : ℝ) (hlam : 220 ≤ lam) :
    (VKBigG lam : ℝ) ^ ((3 : ℝ) / 2) =
      (VKBigG lam : ℝ) * Real.sqrt (VKBigG lam : ℝ) := by
  have hGpos := eta_G_pos lam hlam
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hGpos]
  rw [Real.rpow_one, ← Real.sqrt_eq_rpow]

private lemma eta_G_sqrt_ge_17 (lam : ℝ) (hlam : 220 ≤ lam) :
    (17 : ℝ) ≤ Real.sqrt (VKBigG lam : ℝ) := by
  have hGpos := eta_G_pos lam hlam
  have hG293 := eta_G_ge_293 lam hlam
  have hsq : (17 : ℝ) ^ 2 ≤ (VKBigG lam : ℝ) := by
    calc (17 : ℝ) ^ 2 = 289 := by norm_num
      _ ≤ 293 := by norm_num
      _ ≤ (VKBigG lam : ℝ) := hG293
  exact (Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 17) (le_of_lt hGpos)).mpr hsq

private lemma eta_pos (lam : ℝ) (hlam : 220 ≤ lam) : 0 < VKBigEta lam := by
  have hGpos := eta_G_pos lam hlam
  have hpowpos : (0 : ℝ) < (VKBigG lam : ℝ) ^ ((3 : ℝ) / 2) :=
    Real.rpow_pos_of_pos hGpos _
  unfold VKBigEta
  positivity

private lemma eta_gt_two_div_g3 (lam : ℝ) (hlam : 220 ≤ lam) :
    (2 : ℝ) / (VKBigG lam : ℝ) ^ 3 < VKBigEta lam := by
  have hGpos := eta_G_pos lam hlam
  have hPpos : (0 : ℝ) < (VKBigG lam : ℝ) ^ ((3 : ℝ) / 2) :=
    Real.rpow_pos_of_pos hGpos _
  have hpow := eta_pow_eq lam hlam
  have hs17 := eta_G_sqrt_ge_17 lam hlam
  have hPgt12 : (12 : ℝ) < (VKBigG lam : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [hpow]
    nlinarith [hGpos, hs17, eta_G_ge_293 lam hlam]
  have hG3 : (VKBigG lam : ℝ) ^ 3 =
      (VKBigG lam : ℝ) ^ ((3 : ℝ) / 2) * (VKBigG lam : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [← Real.rpow_natCast (VKBigG lam : ℝ) 3]
    norm_num
    rw [← Real.rpow_add hGpos]
    norm_num
  have hlt : (12 : ℝ) * (VKBigG lam : ℝ) ^ ((3 : ℝ) / 2) <
      (VKBigG lam : ℝ) ^ ((3 : ℝ) / 2) * (VKBigG lam : ℝ) ^ ((3 : ℝ) / 2) :=
    mul_lt_mul_of_pos_right hPgt12 hPpos
  unfold VKBigEta
  rw [div_lt_div_iff₀ (by positivity : (0 : ℝ) < (VKBigG lam : ℝ) ^ 3)
    (by positivity : (0 : ℝ) < 6 * (VKBigG lam : ℝ) ^ ((3 : ℝ) / 2))]
  rw [hG3]
  linarith

private lemma eta_le_inv_two_g (lam : ℝ) (hlam : 220 ≤ lam) :
    VKBigEta lam ≤ 1 / (2 * (VKBigG lam : ℝ)) := by
  have hGpos := eta_G_pos lam hlam
  have hPpos : (0 : ℝ) < (VKBigG lam : ℝ) ^ ((3 : ℝ) / 2) :=
    Real.rpow_pos_of_pos hGpos _
  have hpow := eta_pow_eq lam hlam
  have hs17 := eta_G_sqrt_ge_17 lam hlam
  have hGeP : (VKBigG lam : ℝ) ≤ (VKBigG lam : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [hpow]
    nlinarith [hGpos, hs17]
  unfold VKBigEta
  rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 6 * (VKBigG lam : ℝ) ^ ((3 : ℝ) / 2))
    (by positivity : (0 : ℝ) < 2 * (VKBigG lam : ℝ))]
  linarith

private lemma D_g_sq_eta_eq (lam : ℝ) (hlam : 220 ≤ lam) :
    VKBigD * (VKBigG lam : ℝ) ^ 2 * VKBigEta lam = 5 * Real.sqrt (VKBigG lam : ℝ) := by
  have hGpos := eta_G_pos lam hlam
  have hsqrtpos : (0 : ℝ) < Real.sqrt (VKBigG lam : ℝ) := Real.sqrt_pos.mpr hGpos
  have hpow := eta_pow_eq lam hlam
  have hsq : (Real.sqrt (VKBigG lam : ℝ)) ^ 2 = (VKBigG lam : ℝ) :=
    Real.sq_sqrt (le_of_lt hGpos)
  unfold VKBigD VKBigEta
  rw [hpow]
  field_simp [hGpos.ne', hsqrtpos.ne']
  nlinarith [hsq]

private lemma eta_log_lower (lam : ℝ) (hlam : 220 ≤ lam) :
    (18 : ℝ) / (VKBigG lam : ℝ) ≤
      4 * Real.log (VKBigG lam : ℝ) /
        (VKBigD * (VKBigG lam : ℝ) ^ 2 * VKBigEta lam) := by
  rw [D_g_sq_eta_eq lam hlam]
  exact eta_frac_lower (eta_G_ge_293 lam hlam)

private lemma eta_log_upper (lam : ℝ) (hlam : 220 ≤ lam) :
    4 * Real.log (VKBigG lam : ℝ) /
        (VKBigD * (VKBigG lam : ℝ) ^ 2 * VKBigEta lam) ≤ 4 / 10 := by
  rw [D_g_sq_eta_eq lam hlam]
  exact eta_frac_upper (eta_G_ge_293 lam hlam)

private lemma hN_facts (N : ℕ) (lam : ℝ) (hN2 : 2 ≤ N) (hlam : 220 ≤ lam)
    (hExp : Real.exp (300 * lam ^ 2) ≤ (N : ℝ)) :
    1 ≤ VKBigM1 N ∧ VKBigM1 N ≤ (N : ℝ) ∧
    1 ≤ VKBigM2 N ∧ VKBigM2 N ≤ (N : ℝ) ∧
    1 ≤ (⌊VKBigM1 N⌋₊ : ℝ) ∧
    VKBigM2 N ≤ (⌊VKBigM1 N⌋₊ : ℝ) ∧
    100 * (VKBigG lam : ℝ) ≤ VKBigM2 N ∧
    Real.exp (VKBigD * (VKBigG lam : ℝ) ^ 2) ≤ VKBigM2 N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hlogN : 300 * lam ^ 2 ≤ Real.log (N : ℝ) := by
    calc 300 * lam ^ 2 = Real.log (Real.exp (300 * lam ^ 2)) := (Real.log_exp _).symm
      _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos _) hExp
  have hM1_ge1 : 1 ≤ VKBigM1 N := by
    rw [VKBigM1, VKBigMu1]
    exact Real.one_le_rpow hN1 (by norm_num)
  have hM2_ge1 : 1 ≤ VKBigM2 N := by
    rw [VKBigM2, VKBigMu2]
    exact Real.one_le_rpow hN1 (by norm_num)
  have hM1_le_N : VKBigM1 N ≤ (N : ℝ) := by
    rw [VKBigM1, VKBigMu1]
    calc (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      _ = (N : ℝ) := Real.rpow_one _
  have hM2_le_N : VKBigM2 N ≤ (N : ℝ) := by
    rw [VKBigM2, VKBigMu2]
    calc (N : ℝ) ^ ((1 : ℝ) / 5) ≤ (N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      _ = (N : ℝ) := Real.rpow_one _
  have hM1_floor_ge1 : 1 ≤ (⌊VKBigM1 N⌋₊ : ℝ) := by
    have hnat : 1 ≤ ⌊VKBigM1 N⌋₊ := Nat.le_floor (by simpa using hM1_ge1)
    exact_mod_cast hnat
  have hM2pos : 0 < VKBigM2 N := by
    rw [VKBigM2, VKBigMu2]
    exact Real.rpow_pos_of_pos hNpos _
  have hM2_ge_2M2 : 2 * VKBigM2 N ≤ VKBigM1 N := by
    have hN20 : (2 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 20) := by
      rw [Real.rpow_def_of_pos hNpos]
      have hlog2le : Real.log 2 ≤ Real.log (N : ℝ) * (1 / 20) := by
        have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
        have hbig : (1 : ℝ) ≤ Real.log (N : ℝ) * (1 / 20) := by
          have hnonneg : 0 ≤ lam ^ 2 := sq_nonneg lam
          have h300 : (300 * lam ^ 2) * (1 / 20) ≤ Real.log (N : ℝ) * (1 / 20) :=
            mul_le_mul_of_nonneg_right hlogN (by norm_num)
          have hlam2 : (20 : ℝ) ≤ lam ^ 2 := by nlinarith [hlam]
          linarith
        linarith
      calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
        _ ≤ Real.exp (Real.log (N : ℝ) * (1 / 20)) := Real.exp_le_exp.mpr hlog2le
    have hMeq : VKBigM1 N = VKBigM2 N * (N : ℝ) ^ ((1 : ℝ) / 20) := by
      rw [VKBigM1, VKBigM2, VKBigMu1, VKBigMu2]
      rw [show (1 / 4 : ℝ) = 1 / 5 + 1 / 20 by norm_num, Real.rpow_add hNpos]
    calc 2 * VKBigM2 N = VKBigM2 N * 2 := by ring
      _ ≤ VKBigM2 N * (N : ℝ) ^ ((1 : ℝ) / 20) :=
            mul_le_mul_of_nonneg_left hN20 (le_of_lt hM2pos)
      _ = VKBigM1 N := hMeq.symm
  have hM2_le_floor : VKBigM2 N ≤ (⌊VKBigM1 N⌋₊ : ℝ) := by
    have hlt := Nat.lt_floor_add_one (VKBigM1 N)
    have hM1_ge2 : 2 ≤ VKBigM1 N := by linarith
    linarith
  have hM2_ge_exp60 : Real.exp (60 * lam ^ 2) ≤ VKBigM2 N := by
    rw [VKBigM2, VKBigMu2, Real.rpow_def_of_pos hNpos]
    apply Real.exp_le_exp.mpr
    have h300 : (300 * lam ^ 2) * (1 / 5) ≤ Real.log (N : ℝ) * (1 / 5) :=
      mul_le_mul_of_nonneg_right hlogN (by norm_num)
    linarith
  have h100G : 100 * (VKBigG lam : ℝ) ≤ VKBigM2 N := by
    have hg := (g_bounds lam hlam).2
    have hGle : (VKBigG lam : ℝ) ≤ 2 * lam := by linarith
    have hprod : 0 ≤ (lam - 220) * lam :=
      mul_nonneg (by linarith) (by linarith)
    have hmul : 220 * lam ≤ lam ^ 2 := by nlinarith [hprod]
    have hquad : 200 * lam ≤ 60 * lam ^ 2 + 1 := by nlinarith [hmul]
    have hexp_le : 60 * lam ^ 2 + 1 ≤ Real.exp (60 * lam ^ 2) := Real.add_one_le_exp _
    have hG100 : 100 * (VKBigG lam : ℝ) ≤ 200 * lam := by linarith
    linarith [hM2_ge_exp60]
  have hExpD : Real.exp (VKBigD * (VKBigG lam : ℝ) ^ 2) ≤ VKBigM2 N := by
    have hDg := D_g_sq_le lam hlam
    have h1 : Real.exp (VKBigD * (VKBigG lam : ℝ) ^ 2) ≤ Real.exp (60 * lam ^ 2) :=
      Real.exp_le_exp.mpr hDg
    exact le_trans h1 hM2_ge_exp60
  exact ⟨hM1_ge1, hM1_le_N, hM2_ge1, hM2_le_N, hM1_floor_ge1, hM2_le_floor, h100G, hExpD⟩

theorem vk_big_lambda_params : VKBigLambdaParamsStatement :=
  { hk129 := fun lam hlam => k_ge_129 lam hlam
    hk_range := fun lam hlam => by
      have hb := k_bounds lam hlam
      constructor <;> linarith
    hg_range := fun lam hlam => g_bounds lam hlam
    hg_ge := fun lam hlam => g_ge_293 lam hlam
    hh_range := fun lam hlam => h_bounds lam hlam
    hh_ge := fun lam hlam => h_ge_275 lam hlam
    hT_range := fun lam hlam => T_bounds lam hlam
    hT_ge := fun lam hlam => T_ge_19 lam hlam
    hs_range := fun lam hlam => s_bounds lam hlam
    hs_ge := fun lam hlam => s_ge_2 lam hlam
    hs_le_two_pow := fun lam hlam => s_le_two_pow lam hlam
    hcc := fun lam hlam =>
      ⟨by have := h_ge_275 lam hlam; omega,
       h_le_g lam hlam, g_le_k lam hlam, lam_le_h lam hlam⟩
    hcb := fun lam hlam =>
      ⟨by have := g_ge_293 lam hlam; omega,
       nine_g_le_ten_h lam hlam,
       h_add_two_le_g lam hlam,
       T_add_h lam hlam,
       by have := T_ge_19 lam hlam; omega,
       two_T_le_s lam hlam,
       s_le_half_T lam hlam⟩
    heta := fun lam hlam =>
      ⟨eta_pos lam hlam, eta_gt_two_div_g3 lam hlam, eta_le_inv_two_g lam hlam,
       eta_log_lower lam hlam, eta_log_upper lam hlam⟩
    hD := by unfold VKBigD; norm_num
    hDg := fun lam hlam => D_g_sq_le lam hlam
    hmu := hmu_facts
    hN := fun N lam hN2 hlam hExp => hN_facts N lam hN2 hlam hExp }

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
