import ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums.PerronTwist.TwistedPerron.Aux
import SelbergSieve.Specs.ChenPrimes
import SelbergSieve.Impl.GreenTao.ChenCount.SiftedLower.BFI.BombieriVinogradov.SiegelWalfisz.Perron.Kernel
import SelbergSieve.Impl.GreenTao.ChenCount.SiftedLower.BFI.BombieriVinogradov.SiegelWalfisz.Perron.KernelAtOne
import SelbergSieve.Impl.GreenTao.ChenCount.SiftedLower.BFI.BombieriVinogradov.SiegelWalfisz.Perron.SumBound
import SelbergSieve.Impl.GreenTao.ChenCount.SiftedLower.BFI.BombieriVinogradov.ZeroFreeRegion.DirichletGrowth

noncomputable section
open scoped Classical BigOperators
open MeasureTheory

namespace ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums.PerronTwist
namespace PerronTwistAux

variable {q : ℕ} [NeZero q]

def aA (χ : DirichletCharacter ℂ q) (τ : ℝ) (n : ℕ) : ℂ :=
  (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q) *
    (n : ℂ) ^ (-(τ : ℂ) * Complex.I)

theorem aA_norm (χ : DirichletCharacter ℂ q) (τ : ℝ) (n : ℕ) :
    ‖aA χ τ n‖ ≤ ArithmeticFunction.vonMangoldt n := by
  unfold aA
  by_cases hn : n = 0
  · subst n
    have h0 : ArithmeticFunction.vonMangoldt 0 = 0 := by simp [ArithmeticFunction.vonMangoldt]
    rw [h0]
    simp
  · rw [norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      cpow_twist_norm n hn τ, mul_one]
    simpa using mul_le_mul_of_nonneg_left (χ.norm_le_one _) ArithmeticFunction.vonMangoldt_nonneg

def Fn (χ : DirichletCharacter ℂ q) (τ : ℝ) (X : ℕ) (c : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  LSeries.term (aA χ τ) ((c : ℂ) + (t : ℂ) * Complex.I) n *
    ((X : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) / ((c : ℂ) + (t : ℂ) * Complex.I))

theorem cpow_div_real (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (s : ℂ) :
    ((a / b : ℝ) : ℂ) ^ s = (a : ℂ) ^ s / (b : ℂ) ^ s := by
  have hab : ((a / b : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (div_pos ha hb).ne'
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have h1 : Complex.log ((a / b : ℝ) : ℂ) = Complex.log a - Complex.log b := by
    rw [← Complex.ofReal_log (div_pos ha hb).le, ← Complex.ofReal_log ha.le,
      ← Complex.ofReal_log hb.le, Real.log_div ha.ne' hb.ne']
    push_cast; ring
  rw [Complex.cpow_def_of_ne_zero hab, Complex.cpow_def_of_ne_zero ha',
    Complex.cpow_def_of_ne_zero hb', h1, sub_mul, Complex.exp_sub]

theorem Fn_zero (χ : DirichletCharacter ℂ q) (τ : ℝ) (X : ℕ) (c t : ℝ) : Fn χ τ X c 0 t = 0 := by
  unfold Fn; rw [LSeries.term_zero, zero_mul]

theorem Fn_eq (χ : DirichletCharacter ℂ q) (τ : ℝ) (X : ℕ) (hX : 1 ≤ X) (c : ℝ) (n : ℕ)
    (hn : n ≠ 0) (t : ℝ) :
    Fn χ τ X c n t = aA χ τ n *
      ((((X : ℝ) / n : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) /
        ((c : ℂ) + (t : ℂ) * Complex.I)) := by
  unfold Fn
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hX' : (0 : ℝ) < X := by exact_mod_cast hX
  rw [LSeries.term_of_ne_zero hn, cpow_div_real (X : ℝ) n hX' hn']
  simp only [Complex.ofReal_natCast]
  ring

theorem norm_s_ge (c t : ℝ) (hc : 0 < c) : c ≤ ‖(c : ℂ) + (t : ℂ) * Complex.I‖ := by
  rw [Complex.norm_eq_abs]
  have := Complex.abs_re_le_abs ((c : ℂ) + (t : ℂ) * Complex.I)
  simp at this
  rwa [abs_of_pos hc] at this

theorem s_ne (c t : ℝ) (hc : 0 < c) : (c : ℂ) + (t : ℂ) * Complex.I ≠ 0 := by
  intro h
  have := norm_s_ge c t hc
  rw [h, norm_zero] at this
  linarith

theorem Fn_norm_le (χ : DirichletCharacter ℂ q) (τ : ℝ) (X : ℕ) (hX : 1 ≤ X) (c : ℝ)
    (hc : 0 < c) (n : ℕ) (hn : n ≠ 0) (t : ℝ) :
    ‖Fn χ τ X c n t‖ ≤ ArithmeticFunction.vonMangoldt n * (((X : ℝ) / n) ^ c / c) := by
  rw [Fn_eq χ τ X hX c n hn t, norm_mul, norm_div]
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hX' : (0 : ℝ) < X := by exact_mod_cast hX
  have hy : 0 < (X : ℝ) / n := div_pos hX' hn'
  have h1 : ‖(((X : ℝ) / n : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)‖ = ((X : ℝ) / n) ^ c := by
    rw [Complex.norm_eq_abs, Complex.abs_cpow_eq_rpow_re_of_pos hy]; simp
  rw [h1]
  have hyc : 0 ≤ ((X : ℝ) / n) ^ c := Real.rpow_nonneg hy.le c
  exact mul_le_mul (aA_norm χ τ n) (div_le_div_of_nonneg_left hyc hc (norm_s_ge c t hc))
    (by positivity) ArithmeticFunction.vonMangoldt_nonneg

theorem Fn_cont (χ : DirichletCharacter ℂ q) (τ : ℝ) (X : ℕ) (hX : 1 ≤ X) (c : ℝ) (hc : 0 < c)
    (n : ℕ) : Continuous (Fn χ τ X c n) := by
  by_cases hn : n = 0
  · subst hn
    have : Fn χ τ X c 0 = fun _ => 0 := funext (Fn_zero χ τ X c)
    rw [this]; exact continuous_const
  · have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hX' : (0 : ℝ) < X := by exact_mod_cast hX
    have : Fn χ τ X c n = fun t : ℝ => aA χ τ n *
        ((((X : ℝ) / n : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) /
          ((c : ℂ) + (t : ℂ) * Complex.I)) :=
      funext (Fn_eq χ τ X hX c n hn)
    rw [this]
    refine continuous_const.mul (Continuous.div ?_ (by fun_prop) (fun t => s_ne c t hc))
    exact Continuous.const_cpow (by fun_prop)
      (Or.inl (by exact_mod_cast (div_pos hX' hn').ne'))

theorem Fn_integrableOn (χ : DirichletCharacter ℂ q) (τ : ℝ) (X : ℕ) (hX : 1 ≤ X) (c : ℝ)
    (hc : 0 < c) (T : ℝ) (n : ℕ) : IntegrableOn (Fn χ τ X c n) (Set.Ioc (-T) T) :=
  ((Fn_cont χ τ X hX c hc n).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self

theorem Fn_norm_int_le (χ : DirichletCharacter ℂ q) (τ : ℝ) (X : ℕ) (hX : 1 ≤ X) (c : ℝ)
    (hc : 0 < c) (T : ℝ) (hT : 0 < T) (n : ℕ) :
    ∫ t in Set.Ioc (-T) T, ‖Fn χ τ X c n t‖ ≤
      (ArithmeticFunction.vonMangoldt n * (((X : ℝ) / n) ^ c / c)) * (2 * T) := by
  have hX' : (0 : ℝ) < X := by exact_mod_cast hX
  have hB : 0 ≤ ArithmeticFunction.vonMangoldt n * (((X : ℝ) / n) ^ c / c) := by
    have : 0 ≤ ((X : ℝ) / n) ^ c := Real.rpow_nonneg (div_nonneg hX'.le (Nat.cast_nonneg n)) c
    have := @ArithmeticFunction.vonMangoldt_nonneg n
    positivity
  by_cases hn : n = 0
  · subst hn
    have : (fun t : ℝ => ‖Fn χ τ X c 0 t‖) = fun _ => 0 := by
      funext t; rw [Fn_zero]; simp
    rw [this]; simp only [integral_zero]; positivity
  · calc ∫ t in Set.Ioc (-T) T, ‖Fn χ τ X c n t‖
        ≤ ∫ t in Set.Ioc (-T) T, ArithmeticFunction.vonMangoldt n * (((X : ℝ) / n) ^ c / c) :=
          setIntegral_mono_on (Fn_integrableOn χ τ X hX c hc T n).norm
            ((continuous_const.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self)
            measurableSet_Ioc (fun t _ => Fn_norm_le χ τ X hX c hc n hn t)
      _ = _ := by
        rw [setIntegral_const, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
        ring

theorem vM_summable (X : ℕ) (hX : 1 ≤ X) (c : ℝ) (hc : 1 < c) :
    Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n * (((X : ℝ) / n) ^ c / c)) := by
  have hX' : (0 : ℝ) < X := by exact_mod_cast hX
  have h := (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (c : ℂ))
    (by simpa using hc)).norm
  have h2 := (h.mul_left ((X : ℝ) ^ c / c))
  refine h2.congr (fun n => ?_)
  by_cases hn : n = 0
  · subst hn; simp [LSeries.norm_term_eq]
  · rw [LSeries.norm_term_eq, if_neg hn, Complex.norm_real,
      Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, Complex.ofReal_re,
      Real.div_rpow hX'.le (Nat.cast_nonneg n)]
    ring

theorem Fn_summable (χ : DirichletCharacter ℂ q) (τ : ℝ) (X : ℕ) (hX : 1 ≤ X) (c : ℝ)
    (hc : 1 < c) (T : ℝ) (hT : 0 < T) :
    Summable (fun n : ℕ => ∫ t in Set.Ioc (-T) T, ‖Fn χ τ X c n t‖) :=
  Summable.of_nonneg_of_le (fun n => integral_nonneg (fun t => norm_nonneg _))
    (fun n => Fn_norm_int_le χ τ X hX c (by linarith) T hT n) ((vM_summable X hX c hc).mul_right _)

theorem Fn_hasSum (χ : DirichletCharacter ℂ q) (τ : ℝ) (X : ℕ) (hX : 1 ≤ X) (c : ℝ)
    (hc : 1 < c) (T : ℝ) (hT : 0 < T) :
    HasSum (fun n : ℕ => ∫ t in Set.Ioc (-T) T, Fn χ τ X c n t)
      (∫ t in Set.Ioc (-T) T, ∑' n : ℕ, Fn χ τ X c n t) :=
  hasSum_integral_of_summable_integral_norm (μ := volume.restrict (Set.Ioc (-T) T))
    (F := Fn χ τ X c) (fun n => Fn_integrableOn χ τ X hX c (by linarith) T n)
    (Fn_summable χ τ X hX c hc T hT)

def Jn (χ : DirichletCharacter ℂ q) (τ : ℝ) (X : ℕ) (c T : ℝ) (n : ℕ) : ℂ :=
  (1 / (2 * (Real.pi : ℂ))) * ∫ t in Set.Ioc (-T) T, Fn χ τ X c n t

def Sx (X : ℕ) (c T : ℝ) (n : ℕ) : ℝ :=
  if n = X then 0 else
    ArithmeticFunction.vonMangoldt n * ((X : ℝ) / n) ^ c *
      min 1 (1 / (T * |Real.log ((X : ℝ) / n)|))

theorem Sx_nonneg (X : ℕ) (hX : 1 ≤ X) (c T : ℝ) (hT : 0 < T) (n : ℕ) : 0 ≤ Sx X c T n := by
  unfold Sx
  split_ifs
  · exact le_rfl
  · have hX' : (0 : ℝ) < X := by exact_mod_cast hX
    have h1 : 0 ≤ ((X : ℝ) / n) ^ c := Real.rpow_nonneg (div_nonneg hX'.le (Nat.cast_nonneg n)) c
    have h2 : 0 ≤ min 1 (1 / (T * |Real.log ((X : ℝ) / n)|)) :=
      le_min zero_le_one (by positivity)
    have := @ArithmeticFunction.vonMangoldt_nonneg n
    positivity

theorem Jn_zero (χ : DirichletCharacter ℂ q) (τ : ℝ) (X : ℕ) (c T : ℝ) :
    Jn χ τ X c T 0 = 0 := by
  unfold Jn
  have : Fn χ τ X c 0 = fun _ => 0 := funext (Fn_zero χ τ X c)
  rw [this]; simp

theorem term_ne (χ : DirichletCharacter ℂ q) (τ : ℝ) (X : ℕ) (hX : 1 ≤ X) (c : ℝ)
    (hc : 0 < c) (T : ℝ) (hT : 0 < T) (C1 : ℝ)
    (hC1 : ∀ y c T : ℝ, 0 < y → y ≠ 1 → 0 < c → 0 < T →
      ‖(1 / (2 * (Real.pi : ℂ))) *
          (∫ t in (-T)..T, (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) /
            ((c : ℂ) + (t : ℂ) * Complex.I)) -
        (if 1 < y then (1 : ℂ) else 0)‖ ≤ C1 * y ^ c * min 1 (1 / (T * |Real.log y|)))
    (n : ℕ) (hn0 : n ≠ 0) (hnX : n ≠ X) :
    ‖(if n ∈ Finset.Icc 1 X then aA χ τ n else 0) - Jn χ τ X c T n‖ ≤ C1 * Sx X c T n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hX' : (0 : ℝ) < X := by exact_mod_cast hX
  have hy : 0 < (X : ℝ) / n := div_pos hX' hn'
  have hy1 : (X : ℝ) / n ≠ 1 := by
    intro h
    rw [div_eq_one_iff_eq hn'.ne'] at h
    exact hnX (by exact_mod_cast h.symm)
  have hJ : Jn χ τ X c T n = aA χ τ n * ((1 / (2 * (Real.pi : ℂ))) *
      ∫ t in (-T)..T, ((((X : ℝ) / n : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) /
        ((c : ℂ) + (t : ℂ) * Complex.I))) := by
    unfold Jn
    rw [← intervalIntegral.integral_of_le (by linarith)]
    have : Fn χ τ X c n = fun t : ℝ => aA χ τ n *
        ((((X : ℝ) / n : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) /
          ((c : ℂ) + (t : ℂ) * Complex.I)) := funext (Fn_eq χ τ X hX c n hn0)
    rw [this, intervalIntegral.integral_const_mul]
    ring
  have hiff : n ∈ Finset.Icc 1 X ↔ 1 < (X : ℝ) / n := by
    rw [Finset.mem_Icc, one_lt_div hn']
    constructor
    · rintro ⟨_, h⟩
      have : n < X := Nat.lt_of_le_of_ne h hnX
      exact_mod_cast this
    · intro h
      exact ⟨Nat.one_le_iff_ne_zero.2 hn0, by exact_mod_cast h.le⟩
  have hind : (if n ∈ Finset.Icc 1 X then aA χ τ n else 0) =
      aA χ τ n * (if 1 < (X : ℝ) / n then (1 : ℂ) else 0) := by
    by_cases h : n ∈ Finset.Icc 1 X
    · rw [if_pos h, if_pos (hiff.1 h)]; ring
    · rw [if_neg h, if_neg (fun h' => h (hiff.2 h'))]; ring
  rw [hind, hJ, ← mul_sub, norm_mul, norm_sub_rev]
  have hk := hC1 ((X : ℝ) / n) c T hy hy1 hc hT
  unfold Sx
  rw [if_neg hnX]
  calc ‖aA χ τ n‖ * ‖(1 / (2 * (Real.pi : ℂ))) *
        (∫ t in (-T)..T, ((((X : ℝ) / n : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) /
          ((c : ℂ) + (t : ℂ) * Complex.I))) - (if 1 < (X : ℝ) / n then (1 : ℂ) else 0)‖
      ≤ ArithmeticFunction.vonMangoldt n * (C1 * ((X : ℝ) / n) ^ c *
          min 1 (1 / (T * |Real.log ((X : ℝ) / n)|))) :=
        mul_le_mul (aA_norm χ τ n) hk (norm_nonneg _) ArithmeticFunction.vonMangoldt_nonneg
    _ = _ := by ring

theorem term_X (χ : DirichletCharacter ℂ q) (τ : ℝ) (X : ℕ) (hX : 1 ≤ X) (c : ℝ) (hc : 0 < c)
    (T : ℝ) (hT : 0 < T)
    (hAt : ∀ c T : ℝ, 0 < c → 0 < T →
      ‖(1 / (2 * (Real.pi : ℂ))) *
          (∫ t in (-T)..T, 1 / ((c : ℂ) + (t : ℂ) * Complex.I)) - (1 / 2 : ℂ)‖ ≤ c / T) :
    ‖(if X ∈ Finset.Icc 1 X then aA χ τ X else 0) - Jn χ τ X c T X‖ ≤
      ArithmeticFunction.vonMangoldt X * (c / T + 1 / 2) := by
  have hX' : (0 : ℝ) < X := by exact_mod_cast hX
  have hX0 : X ≠ 0 := by omega
  have hJ : Jn χ τ X c T X = aA χ τ X * ((1 / (2 * (Real.pi : ℂ))) *
      ∫ t in (-T)..T, 1 / ((c : ℂ) + (t : ℂ) * Complex.I)) := by
    unfold Jn
    rw [← intervalIntegral.integral_of_le (by linarith)]
    have : Fn χ τ X c X = fun t : ℝ => aA χ τ X * (1 / ((c : ℂ) + (t : ℂ) * Complex.I)) := by
      funext t
      rw [Fn_eq χ τ X hX c X hX0 t, div_self hX'.ne', Complex.ofReal_one, Complex.one_cpow]
    rw [this, intervalIntegral.integral_const_mul]
    ring
  rw [if_pos (Finset.mem_Icc.2 ⟨hX, le_rfl⟩), hJ]
  have h := hAt c T hc hT
  have h2 : ‖(1 : ℂ) - (1 / (2 * (Real.pi : ℂ))) *
      (∫ t in (-T)..T, 1 / ((c : ℂ) + (t : ℂ) * Complex.I))‖ ≤ c / T + 1 / 2 := by
    set I1 := (1 / (2 * (Real.pi : ℂ))) * (∫ t in (-T)..T, 1 / ((c : ℂ) + (t : ℂ) * Complex.I))
    have e : (1 : ℂ) - I1 = (1 / 2 : ℂ) - (I1 - 1 / 2) := by ring
    rw [e]
    calc ‖(1 / 2 : ℂ) - (I1 - 1 / 2)‖ ≤ ‖(1 / 2 : ℂ)‖ + ‖I1 - 1 / 2‖ := norm_sub_le _ _
      _ ≤ 1 / 2 + c / T := add_le_add (by norm_num) h
      _ = _ := by ring
  have e2 : aA χ τ X - aA χ τ X * ((1 / (2 * (Real.pi : ℂ))) *
      ∫ t in (-T)..T, 1 / ((c : ℂ) + (t : ℂ) * Complex.I)) =
      aA χ τ X * ((1 : ℂ) - (1 / (2 * (Real.pi : ℂ))) *
        (∫ t in (-T)..T, 1 / ((c : ℂ) + (t : ℂ) * Complex.I))) := by ring
  rw [e2, norm_mul]
  exact mul_le_mul (aA_norm χ τ X) h2 (norm_nonneg _) ArithmeticFunction.vonMangoldt_nonneg

theorem main_general (χ : DirichletCharacter ℂ q) (τ : ℝ) (X : ℕ) (hX : 1 ≤ X) (c : ℝ)
    (hc : 1 < c)
    (T : ℝ) (hT : 0 < T) (C1 : ℝ) (hC1p : 0 ≤ C1)
    (hC1 : ∀ y c T : ℝ, 0 < y → y ≠ 1 → 0 < c → 0 < T →
      ‖(1 / (2 * (Real.pi : ℂ))) *
          (∫ t in (-T)..T, (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) /
            ((c : ℂ) + (t : ℂ) * Complex.I)) -
        (if 1 < y then (1 : ℂ) else 0)‖ ≤ C1 * y ^ c * min 1 (1 / (T * |Real.log y|)))
    (hAt : ∀ c T : ℝ, 0 < c → 0 < T →
      ‖(1 / (2 * (Real.pi : ℂ))) *
          (∫ t in (-T)..T, 1 / ((c : ℂ) + (t : ℂ) * Complex.I)) - (1 / 2 : ℂ)‖ ≤ c / T)
    (S : ℝ) (hS : HasSum (Sx X c T) S) :
    ‖(∑ n ∈ Finset.Icc 1 X, aA χ τ n) -
        (1 / (2 * (Real.pi : ℂ))) *
          ∫ t in (-T)..T, LSeries (aA χ τ) ((c : ℂ) + (t : ℂ) * Complex.I) *
            (X : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) / ((c : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      C1 * S + ArithmeticFunction.vonMangoldt X * (c / T + 1 / 2) := by
  have hc0 : 0 < c := by linarith
  have hpt : ∀ t : ℝ, LSeries (aA χ τ) ((c : ℂ) + (t : ℂ) * Complex.I) *
      (X : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) / ((c : ℂ) + (t : ℂ) * Complex.I) =
      ∑' n : ℕ, Fn χ τ X c n t := by
    intro t
    rw [mul_div_assoc]
    unfold LSeries Fn
    rw [← tsum_mul_right]
  have h1 : (∫ t in (-T)..T, LSeries (aA χ τ) ((c : ℂ) + (t : ℂ) * Complex.I) *
      (X : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) / ((c : ℂ) + (t : ℂ) * Complex.I)) =
      ∫ t in Set.Ioc (-T) T, ∑' n : ℕ, Fn χ τ X c n t := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    congr 1; funext t; exact hpt t
  rw [h1]
  have hJ : HasSum (Jn χ τ X c T) ((1 / (2 * (Real.pi : ℂ))) *
      ∫ t in Set.Ioc (-T) T, ∑' n : ℕ, Fn χ τ X c n t) :=
    (Fn_hasSum χ τ X hX c hc T hT).mul_left _
  have hK0 := hasSum_sum_of_ne_finset_zero
    (f := fun n : ℕ => if n ∈ Finset.Icc 1 X then aA χ τ n else 0)
    (s := Finset.Icc 1 X) (fun b hb => if_neg hb)
  have hK : ∑ n ∈ Finset.Icc 1 X, (if n ∈ Finset.Icc 1 X then aA χ τ n else 0) =
      ∑ n ∈ Finset.Icc 1 X, aA χ τ n := Finset.sum_congr rfl (fun n hn => if_pos hn)
  rw [hK] at hK0
  have hD := hK0.sub hJ
  have hvX := @ArithmeticFunction.vonMangoldt_nonneg X
  have hW : 0 ≤ ArithmeticFunction.vonMangoldt X * (c / T + 1 / 2) := by positivity
  refine hD.norm_le_of_bounded (g := fun n : ℕ => C1 * Sx X c T n +
      (if n = X then ArithmeticFunction.vonMangoldt X * (c / T + 1 / 2) else 0))
    ((hS.mul_left C1).add (hasSum_ite_eq X _)) ?_
  intro n
  show ‖(if n ∈ Finset.Icc 1 X then aA χ τ n else 0) - Jn χ τ X c T n‖ ≤ _
  beta_reduce
  by_cases hn0 : n = 0
  · rw [hn0, if_neg (by simp), Jn_zero, sub_zero, norm_zero]
    refine add_nonneg (mul_nonneg hC1p (Sx_nonneg X hX c T hT 0)) ?_
    split_ifs
    · exact hW
    · exact le_rfl
  · by_cases hnX : n = X
    · rw [hnX]
      have : Sx X c T X = 0 := by simp [Sx]
      rw [this, mul_zero, zero_add, if_pos rfl]
      exact term_X χ τ X hX c hc0 T hT hAt
    · have := term_ne χ τ X hX c hc0 T hT C1 hC1 n hn0 hnX
      rw [if_neg hnX, add_zero]
      exact this

theorem LSeries_twist_eq (f : ℕ → ℂ) (τ : ℝ) (s : ℂ) :
    LSeries (fun n : ℕ => f n * (n : ℂ) ^ (-(τ : ℂ) * Complex.I)) s =
      LSeries f (s + (τ : ℂ) * Complex.I) := by
  unfold LSeries
  refine tsum_congr (fun n => ?_)
  by_cases hn : n = 0
  · subst hn
    rw [LSeries.term_zero, LSeries.term_zero]
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    have hpow_ne : ∀ z : ℂ, (n : ℂ) ^ z ≠ 0 := by
      intro z
      rw [Complex.cpow_def_of_ne_zero hn']
      exact Complex.exp_ne_zero _
    have hs_ne : (n : ℂ) ^ s ≠ 0 := hpow_ne s
    have hτ_ne : (n : ℂ) ^ ((τ : ℂ) * Complex.I) ≠ 0 := hpow_ne _
    have hexp : (-(τ : ℂ) * Complex.I) = -((τ : ℂ) * Complex.I) := by ring
    rw [Complex.cpow_add s ((τ : ℂ) * Complex.I) hn', hexp, Complex.cpow_neg]
    rw [mul_div_assoc, div_eq_mul_inv]
    congr 1
    rw [mul_inv_rev]

end PerronTwistAux

theorem perron_truncated_vonMangoldt_char_twist :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (τ : ℝ) (X : ℕ) (T : ℝ),
        2 ≤ X → 2 ≤ T →
        ‖(∑ n ∈ Finset.Icc 1 X,
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q) *
              (n : ℂ) ^ (-(τ : ℂ) * Complex.I)) -
          (1 / (2 * (Real.pi : ℂ))) *
            ∫ t in (-T)..T,
              (-(deriv (DirichletCharacter.LFunction χ)
                  (((1 + 1 / Real.log (X : ℝ) : ℝ) : ℂ) + ((t + τ : ℝ) : ℂ) * Complex.I) /
                DirichletCharacter.LFunction χ
                  (((1 + 1 / Real.log (X : ℝ) : ℝ) : ℂ) + ((t + τ : ℝ) : ℂ) * Complex.I))) *
                (X : ℂ) ^ (((1 + 1 / Real.log (X : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
                (((1 + 1 / Real.log (X : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C * ((X : ℝ) * Real.log ((X : ℝ) * T) ^ 2 / T + Real.log (X : ℝ)) := by
  obtain ⟨C1, hC1p, hC1⟩ := Selberg.perron_kernel_bound
  obtain ⟨C3, hC3p, hC3⟩ := Selberg.perron_error_sum_bound
  refine ⟨C1 * C3 + 2, by positivity, ?_⟩
  intro q _ χ τ X T hX hT
  have hX1 : 1 ≤ X := by omega
  have hX2 : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hlog2 : (0.6931471803 : ℝ) < Real.log X :=
    lt_of_lt_of_le Real.log_two_gt_d9 (Real.log_le_log (by norm_num) hX2)
  have hlogpos : 0 < Real.log (X : ℝ) := by linarith
  have hcpos : 0 < 1 / Real.log (X : ℝ) := by positivity
  have hc1 : 1 < 1 + 1 / Real.log (X : ℝ) := by linarith
  have hc3 : 1 + 1 / Real.log (X : ℝ) ≤ 3 := by
    have : 1 / Real.log (X : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hlogpos]; linarith
    linarith
  have hInt :
      (∫ t in (-T)..T,
        (-(deriv (DirichletCharacter.LFunction χ)
            (((1 + 1 / Real.log (X : ℝ) : ℝ) : ℂ) + ((t + τ : ℝ) : ℂ) * Complex.I) /
          DirichletCharacter.LFunction χ
            (((1 + 1 / Real.log (X : ℝ) : ℝ) : ℂ) + ((t + τ : ℝ) : ℂ) * Complex.I))) *
          (X : ℂ) ^ (((1 + 1 / Real.log (X : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
          (((1 + 1 / Real.log (X : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
      ∫ t in (-T)..T,
        LSeries (PerronTwistAux.aA χ τ)
            (((1 + 1 / Real.log (X : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
          (X : ℂ) ^ (((1 + 1 / Real.log (X : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
          (((1 + 1 / Real.log (X : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    set s : ℂ := ((1 + 1 / Real.log (X : ℝ) : ℝ) : ℂ) + ((t + τ : ℝ) : ℂ) * Complex.I
      with hsdef
    have hs : 1 < s.re := by
      have hre : s.re = 1 + 1 / Real.log (X : ℝ) := by
        rw [hsdef, Complex.add_re, Complex.ofReal_re, Complex.mul_re]
        simp
      rw [hre]
      exact hc1
    have hlog := Selberg.dirichlet_LFunction_log_deriv_eq_LSeries χ hs
    have hlog' : (-(deriv (DirichletCharacter.LFunction χ) s /
        DirichletCharacter.LFunction χ s)) =
          LSeries (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)) s := by
      simpa [neg_div] using hlog
    have hs_eq : s = (((1 + 1 / Real.log (X : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I) +
        (τ : ℂ) * Complex.I := by
      rw [hsdef]
      push_cast
      ring
    have htwist : LSeries (fun n : ℕ =>
          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)) s =
        LSeries (PerronTwistAux.aA χ τ)
          (((1 + 1 / Real.log (X : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
      have htw := PerronTwistAux.LSeries_twist_eq
        (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)) τ
        (((1 + 1 / Real.log (X : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I)
      rw [hs_eq, ← htw]
      rfl
    rw [hlog', htwist]
  rw [hInt]
  obtain ⟨hsum, htsum⟩ := hC3 X T hX hT
  have hmain := PerronTwistAux.main_general χ τ X hX1 (1 + 1 / Real.log (X : ℝ)) hc1 T (by linarith)
    C1 hC1p hC1 (fun c T hc hT => Selberg.perron_kernel_at_one c T hc hT) _
    (hsum : Summable (PerronTwistAux.Sx X (1 + 1 / Real.log (X : ℝ)) T)).hasSum
  refine le_trans hmain ?_
  set M := (X : ℝ) * Real.log ((X : ℝ) * T) ^ 2 / T + Real.log (X : ℝ) with hM
  have hMlog : Real.log (X : ℝ) ≤ M := by
    have : 0 ≤ (X : ℝ) * Real.log ((X : ℝ) * T) ^ 2 / T := by positivity
    rw [hM]; exact le_add_of_nonneg_left this
  have hS : C1 * (∑' n : ℕ, PerronTwistAux.Sx X (1 + 1 / Real.log (X : ℝ)) T n) ≤ C1 * (C3 * M) :=
    mul_le_mul_of_nonneg_left htsum hC1p
  have hvX : ArithmeticFunction.vonMangoldt X ≤ Real.log X := ArithmeticFunction.vonMangoldt_le_log
  have hvX0 := @ArithmeticFunction.vonMangoldt_nonneg X
  have hcT : (1 + 1 / Real.log (X : ℝ)) / T + 1 / 2 ≤ 2 := by
    have : (1 + 1 / Real.log (X : ℝ)) / T ≤ 3 / 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have hE : ArithmeticFunction.vonMangoldt X * ((1 + 1 / Real.log (X : ℝ)) / T + 1 / 2) ≤ 2 * M := by
    calc _ ≤ Real.log X * 2 :=
          mul_le_mul hvX hcT (by positivity) hlogpos.le
      _ ≤ 2 * M := by linarith
  have hMn : 0 ≤ M := le_trans hlogpos.le hMlog
  nlinarith [hS, hE, hMn, hC1p, hC3p]

end ErdosDiscrepancy.Impl.BorweinChoiCoons.PrimeSums.PerronTwist
end

