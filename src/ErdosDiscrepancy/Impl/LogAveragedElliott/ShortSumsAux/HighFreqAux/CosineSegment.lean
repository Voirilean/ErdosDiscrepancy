import SelbergSieve.Impl.GreenTao.ChenCount.SiftedLower.BFI.BombieriVinogradov.SiegelWalfisz.LogDerivRegion.Main
import SelbergSieve.Impl.GreenTao.ChenCount.SiftedLower.BFI.SiegelWalfisz.ZeroFreeRegion.Main
import SelbergSieve.Impl.GreenTao.ChenCount.TripleAmbient.Mertens

/-!
# MRT Appendix A, equation (A.5): the moderate-shift cosine lower bound

For `Y = exp ((log X) ^ (2/3 + ε))` and `(log X)^(1/16)/4 ≤ |β| ≤ (log X)^20/2`,
`∑_{Y < p ≤ X} (1 - |cos (β log p)|) / p ≥ (1 - 2/π) log (log X / log Y) - C`.

Matomäki–Radziwiłł–Tao, *An averaged form of Chowla's conjecture*, `arXiv:1503.05121v3`,
Appendix A, p. 23, obtain it by the method of Granville–Soundararajan, Lemma 2.3.  Here the
function `|cos|` is expanded into its absolutely convergent Fourier series, so that only the
boundedness of `∑_{Y < p ≤ X} p^(-1 - iτ)` is needed.  That bound follows from
`‖ζ'/ζ (σ + iτ)‖ ≪ log² |τ|` (zero-free region and Borel–Carathéodory) integrated over
`σ ∈ [1 + 1/log X, 1 + 1/log Y]`.
-/

noncomputable section

open Complex MeasureTheory Set
open scoped BigOperators

set_option maxHeartbeats 1000000

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-- MRT (A.5), moderate shifts: the cosine lower bound on the primes of `(Y, X]`. -/
def CosineSegmentStatement : Prop :=
  ∃ C X₀ : ℝ, ∀ ε X β : ℝ, 0 < ε → ε < 1 / 4 → X₀ ≤ X →
    Real.log X ^ ((1 : ℝ) / 16) / 4 ≤ |β| → |β| ≤ Real.log X ^ 20 / 2 →
    (1 - 2 / Real.pi) * Real.log (Real.log X / Real.log X ^ ((2 : ℝ) / 3 + ε)) - C ≤
      ∑ p ∈ (Finset.Ioc ⌊Real.exp (Real.log X ^ ((2 : ℝ) / 3 + ε))⌋₊ ⌊X⌋₊).filter Nat.Prime,
        (1 - |Real.cos (β * Real.log p)|) / (p : ℝ)

/-! ### A bound for `ζ'/ζ` to the right of the line `re s = 1` -/

theorem zeta_logDeriv_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ σ τ : ℝ, 1 < σ → σ ≤ 2 → 2 ≤ |τ| →
      ‖deriv riemannZeta ((σ : ℂ) + (τ : ℂ) * I) / riemannZeta ((σ : ℂ) + (τ : ℂ) * I)‖ ≤
        B * Real.log (|τ| + 4) ^ 2 := by
  obtain ⟨CB, hCB, hB⟩ := Selberg.log_deriv_bound_zero_free_disc
  obtain ⟨c₀, hc₀, hc₀4, hzf⟩ := Selberg.dirichlet_LFunction_classical_zero_free
  obtain ⟨Cζ, hCζ0, hCζ⟩ := Selberg.zeta_log_deriv_real_bound
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = c₀ / 8 := ⟨_, rfl⟩
  have hcpos : 0 < c := by rw [hc]; positivity
  have hc32 : c ≤ 1 / 32 := by rw [hc]; linarith
  have hK1 : 0 ≤ CB * (4 + 1 / c) / (4 * c) := by positivity
  have hK2 : 0 ≤ 1 / (2 * c) + Cζ := by positivity
  refine ⟨1 + CB * (4 + 1 / c) / (4 * c) + (1 / (2 * c) + Cζ), by linarith, ?_⟩
  intro σ τ h1 h2 hτ
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log (|τ| + 4) := ⟨_, rfl⟩
  rw [← hL]
  have hτ4 : (6 : ℝ) ≤ |τ| + 4 := by linarith
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hLpos : 0 < L := by linarith
  have hLL : L ≤ L ^ 2 := by nlinarith
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s = (σ : ℂ) + (τ : ℂ) * I := ⟨_, rfl⟩
  rw [← hs]
  have hsre : s.re = σ := by simp [hs]
  have hsim : s.im = τ := by simp [hs]
  have hs1 : s ≠ 1 := by
    intro h
    have : s.im = 0 := by rw [h]; simp
    rw [hsim] at this
    rw [this, abs_zero] at hτ
    linarith
  have hζs : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by rw [hsre]; exact h1)
  by_cases hcase : σ ≤ 1 + 2 * c / L
  · have hcL : c / L ≤ c := div_le_self hcpos.le hL1
    have hcLpos : 0 < c / L := div_pos hcpos hLpos
    obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℂ, s₀ = ((1 + c / L : ℝ) : ℂ) + (τ : ℂ) * I := ⟨_, rfl⟩
    have hs₀re : s₀.re = 1 + c / L := by simp [hs₀]
    have hs₀im : s₀.im = τ := by simp [hs₀]
    obtain ⟨R, hR⟩ : ∃ R : ℝ, R = 4 * (c / L) := ⟨_, rfl⟩
    have hRpos : 0 < R := by rw [hR]; positivity
    have hball : ∀ z ∈ Metric.closedBall s₀ R,
        1 - 3 * (c / L) ≤ z.re ∧ z.re ≤ 2 ∧ 1 ≤ |z.im| ∧ |z.im| ≤ |τ| + 1 := by
      intro z hz
      rw [Metric.mem_closedBall, dist_eq_norm, Complex.norm_eq_abs] at hz
      have h1' := (Complex.abs_re_le_abs (z - s₀)).trans hz
      have h2' := (Complex.abs_im_le_abs (z - s₀)).trans hz
      rw [Complex.sub_re, hs₀re] at h1'
      rw [Complex.sub_im, hs₀im] at h2'
      have h1'' := abs_le.mp h1'
      have h3 := abs_sub_abs_le_abs_sub z.im τ
      have h4 := abs_sub_abs_le_abs_sub τ z.im
      rw [abs_sub_comm τ z.im] at h4
      have hR8 : R ≤ 1 / 8 := by rw [hR]; linarith
      refine ⟨?_, ?_, by linarith, by linarith⟩
      · rw [hR] at h1''; linarith [h1''.1]
      · linarith [h1''.2]
    have hzne : ∀ z ∈ Metric.closedBall s₀ R, Selberg.zetaFactor z ≠ 0 := by
      intro z hz
      obtain ⟨b1, -, b3, b4⟩ := hball z hz
      have hz1 : z ≠ 1 := by
        intro h
        rw [h] at b3
        simp at b3
        linarith
      rw [Selberg.zetaFactor_of_ne_one hz1]
      refine mul_ne_zero (sub_ne_zero.2 hz1) ?_
      have hlog : Real.log (|z.im| + 4) ≤ 2 * L := by
        calc Real.log (|z.im| + 4) ≤ Real.log ((|τ| + 4) ^ 2) := by
              refine Real.log_le_log (by positivity) ?_
              nlinarith [abs_nonneg τ, abs_nonneg z.im]
          _ = 2 * L := by rw [Real.log_pow, hL]; push_cast; ring
      have hlogpos : 0 < Real.log (|z.im| + 4) := Real.log_pos (by linarith [abs_nonneg z.im])
      have hcond : 1 - c₀ / Real.log ((1 : ℕ) * (|z.im| + 2) + 2) ≤ z.re := by
        have e : ((1 : ℕ) : ℝ) * (|z.im| + 2) + 2 = |z.im| + 4 := by push_cast; ring
        rw [e]
        have h5 : c₀ / (2 * L) ≤ c₀ / Real.log (|z.im| + 4) :=
          div_le_div_of_nonneg_left hc₀.le hlogpos hlog
        have h6 : c₀ / (2 * L) = 4 * (c / L) := by
          rw [hc]
          field_simp
          ring
        linarith
      have := hzf 1 (1 : DirichletCharacter ℂ 1) z hcond (Or.inr (Or.inr ⟨rfl, hz1⟩))
      rwa [DirichletCharacter.LFunction_modOne_eq] at this
    have hup : ∀ z ∈ Metric.closedBall s₀ R, ‖Selberg.zetaFactor z‖ ≤ 4 * (|τ| + 4) ^ 2 := by
      intro z hz
      obtain ⟨b1, b2, -, b4⟩ := hball z hz
      have hre : (1 / 2 : ℝ) ≤ z.re := by linarith
      refine (Selberg.zetaFactor_bound_half hre).trans ?_
      have hn : ‖z‖ ≤ |τ| + 3 := by
        rw [Complex.norm_eq_abs]
        refine (Complex.abs_le_abs_re_add_abs_im z).trans ?_
        rw [_root_.abs_of_nonneg (by linarith : (0 : ℝ) ≤ z.re)]
        linarith
      have h0 := norm_nonneg z
      have h5 : (‖z‖ + 1) ^ 2 ≤ (|τ| + 4) ^ 2 := by
        refine pow_le_pow_left₀ (by positivity) (by linarith) 2
      linarith
    have hs₀1 : s₀ ≠ 1 := by
      intro h
      have : s₀.im = 0 := by rw [h]; simp
      rw [hs₀im] at this
      rw [this, abs_zero] at hτ
      linarith
    have hlow : 1 ≤ ‖Selberg.zetaFactor s₀‖ * (1 + L / c) := by
      have hζ0 : riemannZeta s₀ ≠ 0 :=
        riemannZeta_ne_zero_of_one_lt_re (by rw [hs₀re]; linarith)
      have hinv := Selberg.riemannZeta_inv_bound (s := s₀) (by rw [hs₀re]; linarith)
      have e : 1 / (s₀.re - 1) = L / c := by
        rw [hs₀re, add_sub_cancel_left, one_div_div]
      rw [e] at hinv
      have hζpos : 0 < ‖riemannZeta s₀‖ := norm_pos_iff.mpr hζ0
      have h5 : 1 ≤ ‖riemannZeta s₀‖ * (1 + L / c) := by
        have := mul_le_mul_of_nonneg_left hinv hζpos.le
        rwa [mul_inv_cancel₀ hζpos.ne'] at this
      have h6 : 1 ≤ ‖s₀ - 1‖ := by
        have h7 := Complex.abs_im_le_abs (s₀ - 1)
        rw [Complex.sub_im, hs₀im, Complex.one_im, sub_zero] at h7
        rw [Complex.norm_eq_abs]
        linarith
      rw [Selberg.zetaFactor_of_ne_one hs₀1, norm_mul, mul_assoc]
      calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
        _ ≤ ‖s₀ - 1‖ * (‖riemannZeta s₀‖ * (1 + L / c)) :=
          mul_le_mul h6 h5 zero_le_one (norm_nonneg _)
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = 4 * (|τ| + 4) ^ 2 * (1 + L / c) := ⟨_, rfl⟩
    have hLc : 0 ≤ L / c := (div_pos hLpos hcpos).le
    have hy1 : 1 < y := by
      have h5 : (36 : ℝ) ≤ (|τ| + 4) ^ 2 := by nlinarith
      have h6 : 4 * (|τ| + 4) ^ 2 * 1 ≤ 4 * (|τ| + 4) ^ 2 * (1 + L / c) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      rw [hy]
      linarith
    have hypos : 0 < y := by linarith
    obtain ⟨M, hM⟩ : ∃ M : ℝ, M = Real.log y := ⟨_, rfl⟩
    have hM0 : 0 < M := by rw [hM]; exact Real.log_pos hy1
    have hexp : Real.exp M = y := by rw [hM]; exact Real.exp_log hypos
    have hbound : ∀ z ∈ Metric.closedBall s₀ R,
        ‖Selberg.zetaFactor z‖ ≤ Real.exp M * ‖Selberg.zetaFactor s₀‖ := by
      intro z hz
      rw [hexp]
      calc ‖Selberg.zetaFactor z‖ ≤ 4 * (|τ| + 4) ^ 2 := hup z hz
        _ = 4 * (|τ| + 4) ^ 2 * 1 := (mul_one _).symm
        _ ≤ 4 * (|τ| + 4) ^ 2 * (‖Selberg.zetaFactor s₀‖ * (1 + L / c)) :=
          mul_le_mul_of_nonneg_left hlow (by positivity)
        _ = y * ‖Selberg.zetaFactor s₀‖ := by rw [hy]; ring
    have hmem : s ∈ Metric.closedBall s₀ (R / 4) := by
      rw [Metric.mem_closedBall, dist_eq_norm, Complex.norm_eq_abs]
      have e : s - s₀ = ((σ - (1 + c / L) : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [hs, hs₀]
      rw [e, Complex.abs_ofReal, abs_le]
      have h2c : 2 * c / L = 2 * (c / L) := by ring
      rw [h2c] at hcase
      rw [hR]
      constructor <;> linarith
    have hres := hB Selberg.zetaFactor s₀ R M hRpos hM0 Selberg.differentiable_zetaFactor hzne
      hbound s hmem
    have hMK : M ≤ (4 + 1 / c) * L := by
      have h4 : Real.log 4 ≤ L := by
        rw [hL]; exact Real.log_le_log (by norm_num) (by linarith)
      have h5 : Real.log (1 + L / c) ≤ L / c := by
        have := Real.log_le_sub_one_of_pos (show 0 < 1 + L / c by linarith)
        linarith
      have h6 : M = Real.log 4 + 2 * L + Real.log (1 + L / c) := by
        rw [hM, hy, Real.log_mul (by positivity) (by linarith), Real.log_mul (by norm_num)
          (by positivity), Real.log_pow, ← hL]
        push_cast
        ring
      have h7 : (4 + 1 / c) * L = 4 * L + L / c := by ring
      rw [h6, h7]
      linarith
    have hres' : ‖deriv Selberg.zetaFactor s / Selberg.zetaFactor s‖ ≤
        CB * (4 + 1 / c) / (4 * c) * L ^ 2 := by
      refine hres.trans ?_
      have e : CB * (4 + 1 / c) / (4 * c) * L ^ 2 = CB * ((4 + 1 / c) * L) / R := by
        rw [hR]
        field_simp
        ring
      rw [e]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hMK hCB.le) hRpos.le
    have heq := Selberg.zeta_log_deriv_eq_zetaFactor hs1 hζs
    have hinv : ‖1 / (s - 1)‖ ≤ 1 := by
      rw [norm_div, norm_one, div_le_one (norm_pos_iff.mpr (sub_ne_zero.2 hs1))]
      have h7 := Complex.abs_im_le_abs (s - 1)
      rw [Complex.sub_im, hsim, Complex.one_im, sub_zero] at h7
      rw [Complex.norm_eq_abs]
      linarith
    have h8 : ‖deriv riemannZeta s / riemannZeta s‖ ≤
        1 + CB * (4 + 1 / c) / (4 * c) * L ^ 2 := by
      rw [← norm_neg, heq]
      exact (norm_sub_le _ _).trans (add_le_add hinv hres')
    have h9 : (1 : ℝ) ≤ L ^ 2 := hL1.trans hLL
    have h10 : 0 ≤ (1 / (2 * c) + Cζ) * L ^ 2 := mul_nonneg hK2 (sq_nonneg L)
    nlinarith
  · have h := Selberg.LogDerivRegion.norm_logDeriv_le_zeta (1 : DirichletCharacter ℂ 1)
      (s := s) (σ := σ) h1 (by rw [hsre])
    rw [DirichletCharacter.LFunction_modOne_eq] at h
    have h' := hCζ σ h1 h2
    have h3 : 2 * c / L < σ - 1 := by
      have := not_le.1 hcase
      linarith
    have h4 : 1 / (σ - 1) ≤ L / (2 * c) := by
      have h5 : 0 < 2 * c / L := by positivity
      have := one_div_le_one_div_of_le h5 h3.le
      rwa [one_div_div] at this
    have h6 : L / (2 * c) + Cζ ≤ (1 / (2 * c) + Cζ) * L := by
      have h7 : Cζ * 1 ≤ Cζ * L := mul_le_mul_of_nonneg_left hL1 hCζ0
      have e : (1 / (2 * c) + Cζ) * L = L / (2 * c) + Cζ * L := by ring
      rw [e]
      linarith
    have h8 : (1 / (2 * c) + Cζ) * L ≤ (1 / (2 * c) + Cζ) * L ^ 2 :=
      mul_le_mul_of_nonneg_left hLL hK2
    have h9 : 0 ≤ (1 + CB * (4 + 1 / c) / (4 * c)) * L ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg L)
    calc ‖deriv riemannZeta s / riemannZeta s‖ ≤ 1 / (σ - 1) + Cζ := h.trans h'
      _ ≤ (1 / (2 * c) + Cζ) * L ^ 2 := by linarith
      _ ≤ (1 + CB * (4 + 1 / c) / (4 * c) + (1 / (2 * c) + Cζ)) * L ^ 2 := by nlinarith

/-! ### The Dirichlet series of `Λ` and of `Λ / log` -/

/-- The term `Λ(n) n^(-s)`. -/
def vb (s : ℂ) (n : ℕ) : ℂ := (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-s)

/-- The term `Λ(n) n^(-s) / log n`. -/
def va (s : ℂ) (n : ℕ) : ℂ := vb s n / (Real.log n : ℂ)

lemma norm_natCast_cpow' {n : ℕ} (hn : n ≠ 0) (w : ℂ) : ‖(n : ℂ) ^ w‖ = (n : ℝ) ^ w.re := by
  have h : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have e : (n : ℂ) = ((n : ℝ) : ℂ) := by simp
  rw [Complex.norm_eq_abs, e, Complex.abs_cpow_eq_rpow_re_of_pos h]

lemma norm_vb (s : ℂ) (n : ℕ) :
    ‖vb s n‖ = ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-s.re) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [vb]
  · rw [vb, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, norm_natCast_cpow' hn,
      Complex.neg_re]

lemma norm_va (s : ℂ) (n : ℕ) :
    ‖va s n‖ = ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-s.re) / Real.log n := by
  rw [va, norm_div, norm_vb, Complex.norm_real,
    Real.norm_of_nonneg (Real.log_natCast_nonneg n)]

lemma hasSum_vb {s : ℂ} (hs : 1 < s.re) :
    HasSum (vb s) (-deriv riemannZeta s / riemannZeta s) := by
  have h1 := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  have h2 := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
  have e : vb s = LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s := by
    funext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [vb]
    · rw [LSeries.term_of_ne_zero hn, vb, Complex.cpow_neg, div_eq_mul_inv]
  rw [e, ← h2]
  exact h1.hasSum

lemma summable_lambda {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ)) := by
  have h := (hasSum_vb (s := (σ : ℂ)) (by simpa using hσ)).summable.norm
  refine h.congr fun n => ?_
  rw [norm_vb, Complex.ofReal_re]

lemma tsum_lambda_le {Cζ : ℝ}
    (hCζ : ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
      -(deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re ≤ 1 / (σ - 1) + Cζ)
    {σ : ℝ} (hσ : 1 < σ) (hσ2 : σ ≤ 2) :
    ∑' n : ℕ, ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) ≤ 1 / (σ - 1) + Cζ := by
  have h := hasSum_vb (s := (σ : ℂ)) (by simpa using hσ)
  have e : vb (σ : ℂ) =
      fun n : ℕ => ((ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) : ℝ) : ℂ) := by
    funext n
    rw [vb, Complex.ofReal_mul, Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_neg,
      Complex.ofReal_natCast]
  rw [e] at h
  have h' := Complex.hasSum_re h
  simp only [Complex.ofReal_re] at h'
  rw [h'.tsum_eq, neg_div, Complex.neg_re]
  exact hCζ σ hσ hσ2

lemma va_zero (s : ℂ) : va s 0 = 0 := by simp [va]

lemma va_one (s : ℂ) : va s 1 = 0 := by simp [va]

lemma log_natCast_ge_log_two {n : ℕ} (hn : 2 ≤ n) : Real.log 2 ≤ Real.log n :=
  Real.log_le_log (by norm_num) (by exact_mod_cast hn)

lemma summable_va {s : ℂ} (hs : 1 < s.re) : Summable (va s) := by
  refine Summable.of_norm_bounded _ ((summable_lambda hs).div_const (Real.log 2)) fun n => ?_
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h0 : 0 ≤ ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-s.re) :=
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  rcases n with _ | _ | m
  · rw [va_zero, norm_zero]; exact div_nonneg h0 h2.le
  · rw [va_one, norm_zero]; exact div_nonneg h0 h2.le
  · rw [norm_va]
    exact div_le_div_of_nonneg_left h0 h2 (log_natCast_ge_log_two (by omega))

/-- The series of `Λ(n) n^(-s) / log n`. -/
def gS (s : ℂ) : ℂ := ∑' n, va s n

/-- `gS` is a primitive of `ζ'/ζ` along horizontal segments. -/
lemma gS_sub (τ σ₁ σ₂ : ℝ) (h1 : 1 < σ₁) (h12 : σ₁ ≤ σ₂) :
    gS ((σ₁ : ℂ) + (τ : ℂ) * I) - gS ((σ₂ : ℂ) + (τ : ℂ) * I) =
      ∫ σ in σ₁..σ₂, -deriv riemannZeta ((σ : ℂ) + (τ : ℂ) * I) /
        riemannZeta ((σ : ℂ) + (τ : ℂ) * I) := by
  obtain ⟨s, hs⟩ : ∃ s : ℝ → ℂ, s = fun σ : ℝ => (σ : ℂ) + (τ : ℂ) * I := ⟨_, rfl⟩
  have es : ∀ σ : ℝ, (σ : ℂ) + (τ : ℂ) * I = s σ := fun σ => by rw [hs]
  simp only [es]
  have hsre : ∀ σ, (s σ).re = σ := fun σ => by simp [hs]
  have hscont : Continuous s := by
    rw [hs]
    exact Complex.continuous_ofReal.add continuous_const
  have hsderiv : ∀ σ : ℝ, HasDerivAt s 1 σ := fun σ => by
    rw [hs]
    exact (Complex.ofRealCLM.hasDerivAt (x := σ)).add_const _
  have hcont : ∀ n : ℕ, Continuous fun σ : ℝ => vb (s σ) n := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · have e : (fun σ : ℝ => vb (s σ) 0) = fun _ => 0 := by
        funext σ
        simp [vb]
      rw [e]
      exact continuous_const
    · exact continuous_const.mul (Continuous.const_cpow hscont.neg (Or.inl (Nat.cast_ne_zero.2 hn)))
  have hterm : ∀ n : ℕ, (∫ σ in σ₁..σ₂, vb (s σ) n) = va (s σ₁) n - va (s σ₂) n := by
    intro n
    rcases lt_or_le n 2 with hn | hn
    · have hL : ArithmeticFunction.vonMangoldt n = 0 := by
        interval_cases n <;> simp
      simp [va, vb, hL]
    have hn0 : n ≠ 0 := by omega
    have hlog : (Real.log n : ℂ) ≠ 0 := by
      have : 0 < Real.log n :=
        lt_of_lt_of_le (Real.log_pos (by norm_num)) (log_natCast_ge_log_two hn)
      exact_mod_cast this.ne'
    have hcp : ∀ σ : ℝ, (n : ℂ) ^ (-(s σ)) = Complex.exp (-(s σ) * (Real.log n : ℂ)) := by
      intro σ
      rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.2 hn0), Complex.natCast_log, mul_comm]
    have hd : ∀ σ : ℝ, HasDerivAt
        (fun σ : ℝ => -(ArithmeticFunction.vonMangoldt n : ℂ) *
          Complex.exp (-(s σ) * (Real.log n : ℂ)) / (Real.log n : ℂ))
        (vb (s σ) n) σ := by
      intro σ
      have h := ((((hsderiv σ).neg.mul_const (Real.log n : ℂ)).cexp).const_mul
        (-(ArithmeticFunction.vonMangoldt n : ℂ))).div_const (Real.log n : ℂ)
      refine h.congr_deriv ?_
      rw [vb, hcp, div_eq_iff hlog]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun σ _ => hd σ)
      ((hcont n).intervalIntegrable σ₁ σ₂)]
    simp only [va, vb, hcp]
    ring
  have hr := summable_lambda h1
  have hsum : HasSum (fun n : ℕ => ∫ σ in σ₁..σ₂, vb (s σ) n)
      (∫ σ in σ₁..σ₂, -deriv riemannZeta (s σ) / riemannZeta (s σ)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ => ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ₁))
      (fun n => (hcont n).aestronglyMeasurable) (fun n => ?_) ?_ ?_ ?_
    · refine Filter.Eventually.of_forall fun σ hσ => ?_
      rw [uIoc_of_le h12] at hσ
      rw [norm_vb, hsre]
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      refine mul_le_mul_of_nonneg_left ?_ ArithmeticFunction.vonMangoldt_nonneg
      refine Real.rpow_le_rpow_of_exponent_le ?_ (by linarith [hσ.1])
      exact_mod_cast Nat.pos_of_ne_zero hn
    · exact Filter.Eventually.of_forall fun _ _ => hr
    · exact intervalIntegrable_const
    · refine Filter.Eventually.of_forall fun σ hσ => ?_
      rw [uIoc_of_le h12] at hσ
      exact hasSum_vb (by rw [hsre]; linarith [hσ.1])
  simp only [hterm] at hsum
  have h3 := (summable_va (s := s σ₁) (by rw [hsre]; exact h1)).hasSum
  have h4 := (summable_va (s := s σ₂) (by rw [hsre]; linarith)).hasSum
  exact (h3.sub h4).unique hsum

/-- The partial sum at height `1` is within a constant of the series at `1 + 1 / log X`. -/
lemma partial_close {Cζ : ℝ} (hCζ0 : 0 ≤ Cζ)
    (hCζ : ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
      -(deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re ≤ 1 / (σ - 1) + Cζ)
    (τ X : ℝ) (hX0 : 0 < X) (hX : 1 ≤ Real.log X) :
    ‖(∑ n ∈ Finset.range (⌊X⌋₊ + 1), va (((1 : ℝ) : ℂ) + (τ : ℂ) * I) n) -
        gS (((1 + 1 / Real.log X : ℝ) : ℂ) + (τ : ℂ) * I)‖ ≤ (Real.exp 1 + 1) * (1 + Cζ) := by
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = Real.log X := ⟨_, rfl⟩
  rw [← hθ] at hX ⊢
  have hθpos : 0 < θ := by linarith
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = 1 + 1 / θ := ⟨_, rfl⟩
  rw [← hσ]
  have hσ1 : 1 < σ := by
    have : 0 < 1 / θ := by positivity
    linarith
  have hσ2 : σ ≤ 2 := by
    have : 1 / θ ≤ 1 := by rw [div_le_one hθpos]; exact hX
    linarith
  have hσθ : σ - 1 = 1 / θ := by rw [hσ]; ring
  obtain ⟨s₁, hs₁⟩ : ∃ s₁ : ℂ, s₁ = ((1 : ℝ) : ℂ) + (τ : ℂ) * I := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s = (σ : ℂ) + (τ : ℂ) * I := ⟨_, rfl⟩
  rw [← hs₁, ← hs]
  have hs₁re : s₁.re = 1 := by simp [hs₁]
  have hsre : s.re = σ := by simp [hs]
  have hr := summable_lambda hσ1
  have hr0 : ∀ n : ℕ, 0 ≤ ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) := fun n =>
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have htot : ∑' n : ℕ, ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) ≤ θ + Cζ := by
    have h := tsum_lambda_le hCζ hσ1 hσ2
    rwa [hσθ, one_div_one_div] at h
  have hsplit : gS s = (∑ n ∈ Finset.range (⌊X⌋₊ + 1), va s n) +
      ∑' n, va s (n + (⌊X⌋₊ + 1)) :=
    (sum_add_tsum_nat_add _ (summable_va (by rw [hsre]; exact hσ1))).symm
  rw [hsplit, ← sub_sub, ← Finset.sum_sub_distrib]
  -- the head
  have hhead : ‖∑ n ∈ Finset.range (⌊X⌋₊ + 1), (va s₁ n - va s n)‖ ≤
      Real.exp 1 * (1 + Cζ) := by
    have hterm : ∀ n ∈ Finset.range (⌊X⌋₊ + 1), ‖va s₁ n - va s n‖ ≤
        Real.exp 1 / θ * (ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ)) := by
      intro n hn
      rcases lt_or_le n 2 with h2 | h2
      · have e : va s₁ n - va s n = 0 := by
          interval_cases n <;> simp [va_zero, va_one]
        rw [e, norm_zero]
        exact mul_nonneg (by positivity) (hr0 n)
      have hn0 : n ≠ 0 := by omega
      have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
      have hlog : 0 < Real.log n :=
        lt_of_lt_of_le (Real.log_pos (by norm_num)) (log_natCast_ge_log_two h2)
      have hnX : (n : ℝ) ≤ X := by
        have : n ≤ ⌊X⌋₊ := by
          have := Finset.mem_range.1 hn
          omega
        exact le_trans (by exact_mod_cast this) (Nat.floor_le hX0.le)
      have hlogX : Real.log n ≤ θ := by rw [hθ]; exact Real.log_le_log hnpos hnX
      have hfac : va s n = va s₁ n * (((n : ℝ) ^ (-(σ - 1)) : ℝ) : ℂ) := by
        have e : (n : ℂ) ^ (-s) = (n : ℂ) ^ (-s₁) * (((n : ℝ) ^ (-(σ - 1)) : ℝ) : ℂ) := by
          rw [Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast,
            ← Complex.cpow_add _ _ (Nat.cast_ne_zero.2 hn0)]
          congr 1
          rw [hs, hs₁]
          push_cast
          ring
        rw [va, va, vb, vb, e]
        ring
      have hle1 : (n : ℝ) ^ (-(σ - 1)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ n))
          (by linarith)
      have hge : 1 - (σ - 1) * Real.log n ≤ (n : ℝ) ^ (-(σ - 1)) := by
        rw [Real.rpow_def_of_pos hnpos]
        have := Real.add_one_le_exp (Real.log n * -(σ - 1))
        linarith
      have hn1 : (n : ℝ) ^ (-(1 : ℝ)) ≤ Real.exp 1 * (n : ℝ) ^ (-σ) := by
        have e : (n : ℝ) ^ (-(1 : ℝ)) = (n : ℝ) ^ (σ - 1) * (n : ℝ) ^ (-σ) := by
          rw [← Real.rpow_add hnpos]
          congr 1
          ring
        rw [e]
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hnpos.le _)
        rw [Real.rpow_def_of_pos hnpos, Real.exp_le_exp, hσθ, mul_one_div, div_le_one hθpos]
        exact hlogX
      have hdiff : va s₁ n - va s n =
          va s₁ n * ((1 - (n : ℝ) ^ (-(σ - 1)) : ℝ) : ℂ) := by
        rw [hfac]
        push_cast
        ring
      rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_va, hs₁re]
      have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
      calc ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-(1 : ℝ)) / Real.log n *
            (1 - (n : ℝ) ^ (-(σ - 1)))
          ≤ ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-(1 : ℝ)) / Real.log n *
            ((σ - 1) * Real.log n) := by
            refine mul_le_mul_of_nonneg_left (by linarith) ?_
            exact div_nonneg (mul_nonneg hΛ (Real.rpow_nonneg hnpos.le _)) hlog.le
        _ = (σ - 1) * (ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-(1 : ℝ))) := by
            rw [div_mul_eq_mul_div, div_eq_iff hlog.ne']
            ring
        _ ≤ (σ - 1) * (ArithmeticFunction.vonMangoldt n * (Real.exp 1 * (n : ℝ) ^ (-σ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn1 hΛ) (by linarith)
        _ = Real.exp 1 / θ * (ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ)) := by
            rw [hσθ]
            ring
    refine (norm_sum_le_of_le _ hterm).trans ?_
    rw [← Finset.mul_sum]
    have h1 : ∑ n ∈ Finset.range (⌊X⌋₊ + 1),
        ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) ≤ θ + Cζ :=
      (sum_le_tsum _ (fun n _ => hr0 n) hr).trans htot
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
    have h2 : Real.exp 1 / θ * (θ + Cζ) = Real.exp 1 * (1 + Cζ / θ) := by
      field_simp
    have h3 : Cζ / θ ≤ Cζ := div_le_self hCζ0 hX
    rw [h2]
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos 1).le
  -- the tail
  have htail : ‖∑' n, va s (n + (⌊X⌋₊ + 1))‖ ≤ 1 + Cζ := by
    have hshift : Summable fun n : ℕ =>
        ArithmeticFunction.vonMangoldt (n + (⌊X⌋₊ + 1)) *
          ((n + (⌊X⌋₊ + 1) : ℕ) : ℝ) ^ (-σ) :=
      (summable_nat_add_iff (f := fun m : ℕ => ArithmeticFunction.vonMangoldt m * (m : ℝ) ^ (-σ))
        (⌊X⌋₊ + 1)).2 hr
    have hterm : ∀ n : ℕ, ‖va s (n + (⌊X⌋₊ + 1))‖ ≤
        ArithmeticFunction.vonMangoldt (n + (⌊X⌋₊ + 1)) *
          ((n + (⌊X⌋₊ + 1) : ℕ) : ℝ) ^ (-σ) / θ := by
      intro n
      have hXm : X < ((n + (⌊X⌋₊ + 1) : ℕ) : ℝ) :=
        Nat.lt_of_floor_lt (by omega)
      have hlog : θ ≤ Real.log ((n + (⌊X⌋₊ + 1) : ℕ) : ℝ) := by
        rw [hθ]; exact Real.log_le_log hX0 hXm.le
      rw [norm_va, hsre]
      exact div_le_div_of_nonneg_left (hr0 _) hθpos hlog
    have hsn : Summable fun n => ‖va s (n + (⌊X⌋₊ + 1))‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm (hshift.div_const θ)
    refine (norm_tsum_le_tsum_norm hsn).trans ?_
    refine (tsum_le_tsum hterm hsn (hshift.div_const θ)).trans ?_
    rw [tsum_div_const]
    have h1 : ∑' n : ℕ, ArithmeticFunction.vonMangoldt (n + (⌊X⌋₊ + 1)) *
        ((n + (⌊X⌋₊ + 1) : ℕ) : ℝ) ^ (-σ) ≤ θ + Cζ := by
      have h2 := sum_add_tsum_nat_add (⌊X⌋₊ + 1) hr
      have h3 : 0 ≤ ∑ n ∈ Finset.range (⌊X⌋₊ + 1),
          ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) :=
        Finset.sum_nonneg fun n _ => hr0 n
      linarith
    rw [div_le_iff₀ hθpos]
    have h4 : Cζ * 1 ≤ Cζ * θ := mul_le_mul_of_nonneg_left hX hCζ0
    nlinarith
  calc _ ≤ ‖∑ n ∈ Finset.range (⌊X⌋₊ + 1), (va s₁ n - va s n)‖ +
        ‖∑' n, va s (n + (⌊X⌋₊ + 1))‖ := norm_sub_le _ _
    _ ≤ Real.exp 1 * (1 + Cζ) + (1 + Cζ) := add_le_add hhead htail
    _ = (Real.exp 1 + 1) * (1 + Cζ) := by ring

/-! ### Prime powers -/

lemma sum_Icc_inv_mul_pred (N : ℕ) (hN : 1 ≤ N) :
    ∑ m ∈ Finset.Icc 2 N, (1 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) = 1 - 1 / (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    have hN0 : (N : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    rw [add_sub_cancel_right]
    field_simp
    ring

/-- The reciprocals of the proper prime powers add up to at most `1`. -/
lemma sum_properPrimePow_le (N : ℕ) :
    ∑ n ∈ (Finset.range (N + 1)).filter (fun n => IsPrimePow n ∧ ¬ n.Prime),
      (1 : ℝ) / n ≤ 1 := by
  classical
  have hsub : (Finset.range (N + 1)).filter (fun n => IsPrimePow n ∧ ¬ n.Prime) ⊆
      (Finset.Icc 2 N ×ˢ Finset.Icc 2 N).image (fun q : ℕ × ℕ => q.1 ^ q.2) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_range] at hn
    obtain ⟨hnN, hpp, hnp⟩ := hn
    obtain ⟨p, k, hp, hk, hpk⟩ := (isPrimePow_nat_iff n).1 hpp
    have hk2 : 2 ≤ k := by
      by_contra h
      have hk1 : k = 1 := by omega
      rw [hk1, pow_one] at hpk
      exact hnp (hpk ▸ hp)
    have hpn : p ≤ n := hpk ▸ Nat.le_self_pow (by omega) p
    have hkn : k < n := hpk ▸ Nat.lt_pow_self hp.one_lt
    rw [Finset.mem_image]
    refine ⟨(p, k), ?_, hpk⟩
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    have := hp.two_le
    exact ⟨⟨by omega, by omega⟩, ⟨hk2, by omega⟩⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun n _ _ => by positivity)).trans ?_
  refine (Finset.sum_image_le_of_nonneg (fun n _ => by positivity)).trans ?_
  rw [Finset.sum_product]
  have hinner : ∀ m ∈ Finset.Icc 2 N,
      ∑ k ∈ Finset.Icc 2 N, (1 : ℝ) / ((m ^ k : ℕ) : ℝ) ≤ 1 / ((m : ℝ) * ((m : ℝ) - 1)) := by
    intro m hm
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.1 hm).1
    have hm0 : (m : ℝ) ≠ 0 := by linarith
    have hm1 : (m : ℝ) - 1 ≠ 0 := by
      intro h; linarith
    have hx1 : (1 : ℝ) / m < 1 := by
      rw [div_lt_one (by linarith)]; linarith
    have e : ∑ k ∈ Finset.Icc 2 N, (1 : ℝ) / ((m ^ k : ℕ) : ℝ) =
        ∑ k ∈ Finset.Ico 2 (N + 1), ((1 : ℝ) / m) ^ k := by
      refine Finset.sum_congr ?_ fun k _ => ?_
      · ext k
        simp only [Finset.mem_Icc, Finset.mem_Ico]
        omega
      · rw [div_pow, one_pow]
        push_cast
        rfl
    rw [e]
    refine (geom_sum_Ico_le_of_lt_one (by positivity) hx1).trans_eq ?_
    field_simp
    ring
  refine (Finset.sum_le_sum hinner).trans ?_
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rw [sum_Icc_inv_mul_pred N hN]
  have : (0 : ℝ) ≤ 1 / N := by positivity
  linarith

lemma va_prime {p : ℕ} (hp : p.Prime) (s : ℂ) : va s p = (p : ℂ) ^ (-s) := by
  have hlog : (Real.log p : ℂ) ≠ 0 := by
    have : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
    exact_mod_cast this.ne'
  rw [va, vb, ArithmeticFunction.vonMangoldt_apply_prime hp]
  exact mul_div_cancel_left₀ _ hlog

lemma norm_va_not_prime (τ : ℝ) {n : ℕ} (hn : ¬ n.Prime) :
    ‖va (((1 : ℝ) : ℂ) + (τ : ℂ) * I) n‖ ≤ if IsPrimePow n ∧ ¬ n.Prime then (1 : ℝ) / n else 0 := by
  have hre : (((1 : ℝ) : ℂ) + (τ : ℂ) * I).re = 1 := by simp
  rw [norm_va, hre]
  by_cases h : IsPrimePow n
  · rw [if_pos ⟨h, hn⟩, Real.rpow_neg_one]
    have hn1 : 1 < n := h.one_lt
    have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn1)
    rw [div_le_iff₀ hlog, one_div, mul_comm (n : ℝ)⁻¹]
    exact mul_le_mul_of_nonneg_right ArithmeticFunction.vonMangoldt_le_log (by positivity)
  · have hΛ : ArithmeticFunction.vonMangoldt n = 0 :=
      ArithmeticFunction.vonMangoldt_eq_zero_iff.2 h
    rw [if_neg (fun h' => h h'.1), hΛ, zero_mul, zero_div]

/-! ### The prime sum -/

/-- `∑_{Y < p ≤ X} p^(-1 - iτ)` is bounded uniformly in the stated range. -/
theorem prime_cpow_sum_bound :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ X Y τ : ℝ, 0 < Y → Y ≤ X → 1 ≤ Real.log Y →
      Real.log X ^ ((1 : ℝ) / 2) ≤ Real.log Y → 2 ≤ |τ| →
      Real.log (|τ| + 4) ≤ 24 * Real.log (Real.log X) →
      ‖∑ p ∈ (Finset.Ioc ⌊Y⌋₊ ⌊X⌋₊).filter Nat.Prime,
        (p : ℂ) ^ (-(((1 : ℝ) : ℂ) + (τ : ℂ) * I))‖ ≤ C₂ := by
  obtain ⟨B, hB, hBd⟩ := zeta_logDeriv_bound
  obtain ⟨Cζ, hCζ0, hCζ⟩ := Selberg.zeta_log_deriv_real_bound
  have hC₁ : 0 ≤ (Real.exp 1 + 1) * (1 + Cζ) := by
    have := (Real.exp_pos 1).le
    positivity
  refine ⟨2 * ((Real.exp 1 + 1) * (1 + Cζ)) + B * 9216 + 1, by positivity, ?_⟩
  intro X Y τ hY0 hYX hY1 hhalf hτ hlogτ
  have hX0 : 0 < X := lt_of_lt_of_le hY0 hYX
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = Real.log X := ⟨_, rfl⟩
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = Real.log Y := ⟨_, rfl⟩
  have hlamθ : lam ≤ θ := by rw [hlam, hθ]; exact Real.log_le_log hY0 hYX
  have hθ1 : 1 ≤ θ := (hlam ▸ hY1).trans hlamθ
  have hlam1 : 1 ≤ lam := hlam ▸ hY1
  have hθpos : 0 < θ := by linarith
  have hlampos : 0 < lam := by linarith
  have hX1 : 1 ≤ Real.log X := hθ ▸ hθ1
  obtain ⟨σX, hσX⟩ : ∃ σX : ℝ, σX = 1 + 1 / Real.log X := ⟨_, rfl⟩
  obtain ⟨σY, hσY⟩ : ∃ σY : ℝ, σY = 1 + 1 / Real.log Y := ⟨_, rfl⟩
  rw [← hθ] at hσX
  rw [← hlam] at hσY
  have hXc := partial_close hCζ0 hCζ τ X hX0 hX1
  have hYc := partial_close hCζ0 hCζ τ Y hY0 hY1
  rw [← hθ, ← hσX] at hXc
  rw [← hlam, ← hσY] at hYc
  have h1X : 1 < σX := by
    have : 0 < 1 / θ := by positivity
    linarith
  have hXY : σX ≤ σY := by
    have := one_div_le_one_div_of_le hlampos hlamθ
    linarith
  have hY2 : σY ≤ 2 := by
    have : 1 / lam ≤ 1 := by rw [div_le_one hlampos]; exact hlam1
    linarith
  -- the difference of the series
  have hG : ‖gS ((σX : ℂ) + (τ : ℂ) * I) - gS ((σY : ℂ) + (τ : ℂ) * I)‖ ≤ B * 9216 := by
    rw [gS_sub τ σX σY h1X hXY]
    have hint : ∀ σ ∈ uIoc σX σY,
        ‖-deriv riemannZeta ((σ : ℂ) + (τ : ℂ) * I) / riemannZeta ((σ : ℂ) + (τ : ℂ) * I)‖ ≤
          B * Real.log (|τ| + 4) ^ 2 := by
      intro σ hσ
      rw [uIoc_of_le hXY] at hσ
      rw [neg_div, norm_neg]
      exact hBd σ τ (by linarith [hσ.1]) (hσ.2.trans hY2) hτ
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hint).trans ?_
    rw [_root_.abs_of_nonneg (show (0 : ℝ) ≤ σY - σX by linarith)]
    have hlen : σY - σX ≤ 1 / lam := by
      have : 0 ≤ 1 / θ := by positivity
      linarith
    have hL0 : 0 ≤ Real.log (|τ| + 4) := Real.log_nonneg (by linarith [abs_nonneg τ])
    have hq : Real.log θ ≤ 4 * θ ^ ((1 : ℝ) / 4) := by
      have h := Real.log_le_rpow_div hθpos.le (ε := 1 / 4) (by norm_num)
      rwa [div_eq_mul_inv, mul_comm, show ((1 : ℝ) / 4)⁻¹ = 4 by norm_num] at h
    have hL : Real.log (|τ| + 4) ≤ 96 * θ ^ ((1 : ℝ) / 4) := by
      rw [← hθ] at hlogτ
      linarith
    have hq2 : (θ ^ ((1 : ℝ) / 4)) ^ 2 = θ ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_natCast (θ ^ ((1 : ℝ) / 4)) 2, ← Real.rpow_mul hθpos.le]
      norm_num
    have hL2 : Real.log (|τ| + 4) ^ 2 ≤ 9216 * lam := by
      calc Real.log (|τ| + 4) ^ 2 ≤ (96 * θ ^ ((1 : ℝ) / 4)) ^ 2 := pow_le_pow_left₀ hL0 hL 2
        _ = 9216 * θ ^ ((1 : ℝ) / 2) := by rw [mul_pow, hq2]; norm_num
        _ ≤ 9216 * lam := by
          rw [← hθ, ← hlam] at hhalf
          linarith
    calc B * Real.log (|τ| + 4) ^ 2 * (σY - σX)
        ≤ B * (9216 * lam) * (1 / lam) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hL2 hB.le) hlen (by linarith) ?_
          exact mul_nonneg hB.le (by positivity)
      _ = B * 9216 := by
        field_simp
        ring
  -- the partial sums
  obtain ⟨s₁, hs₁⟩ : ∃ s₁ : ℂ, s₁ = ((1 : ℝ) : ℂ) + (τ : ℂ) * I := ⟨_, rfl⟩
  rw [← hs₁] at hXc hYc ⊢
  have hfloor : ⌊Y⌋₊ ≤ ⌊X⌋₊ := Nat.floor_mono hYX
  have hIoc : ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊X⌋₊, va s₁ n =
      (∑ n ∈ Finset.range (⌊X⌋₊ + 1), va s₁ n) -
        ∑ n ∈ Finset.range (⌊Y⌋₊ + 1), va s₁ n := by
    have e : Finset.Ioc ⌊Y⌋₊ ⌊X⌋₊ = Finset.Ico (⌊Y⌋₊ + 1) (⌊X⌋₊ + 1) := by
      ext n
      simp only [Finset.mem_Ioc, Finset.mem_Ico]
      omega
    rw [e, Finset.sum_Ico_eq_sub _ (by omega)]
  have hIocle : ‖∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊X⌋₊, va s₁ n‖ ≤
      2 * ((Real.exp 1 + 1) * (1 + Cζ)) + B * 9216 := by
    rw [hIoc]
    have e : (∑ n ∈ Finset.range (⌊X⌋₊ + 1), va s₁ n) -
          ∑ n ∈ Finset.range (⌊Y⌋₊ + 1), va s₁ n =
        ((∑ n ∈ Finset.range (⌊X⌋₊ + 1), va s₁ n) - gS ((σX : ℂ) + (τ : ℂ) * I)) -
          ((∑ n ∈ Finset.range (⌊Y⌋₊ + 1), va s₁ n) - gS ((σY : ℂ) + (τ : ℂ) * I)) +
          (gS ((σX : ℂ) + (τ : ℂ) * I) - gS ((σY : ℂ) + (τ : ℂ) * I)) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add ((norm_sub_le _ _).trans (add_le_add hXc hYc)) hG).trans_eq ?_
    ring
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Ioc ⌊Y⌋₊ ⌊X⌋₊) Nat.Prime
    (fun n => va s₁ n)
  have hprime : ∑ p ∈ (Finset.Ioc ⌊Y⌋₊ ⌊X⌋₊).filter Nat.Prime, (p : ℂ) ^ (-s₁) =
      ∑ p ∈ (Finset.Ioc ⌊Y⌋₊ ⌊X⌋₊).filter Nat.Prime, va s₁ p :=
    Finset.sum_congr rfl fun p hp => (va_prime (Finset.mem_filter.1 hp).2 s₁).symm
  have hnp : ‖∑ n ∈ (Finset.Ioc ⌊Y⌋₊ ⌊X⌋₊).filter (fun n => ¬ n.Prime), va s₁ n‖ ≤ 1 := by
    have hle : ∀ n ∈ (Finset.Ioc ⌊Y⌋₊ ⌊X⌋₊).filter (fun n => ¬ n.Prime),
        ‖va s₁ n‖ ≤ if IsPrimePow n ∧ ¬ n.Prime then (1 : ℝ) / n else 0 := fun n hn => by
      rw [hs₁]
      exact norm_va_not_prime τ (Finset.mem_filter.1 hn).2
    refine (norm_sum_le_of_le _ hle).trans ?_
    refine le_trans ?_ (sum_properPrimePow_le ⌊X⌋₊)
    rw [Finset.sum_filter (fun n : ℕ => IsPrimePow n ∧ ¬ n.Prime)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => ?_)
    · intro n hn
      have h := (Finset.mem_filter.1 hn).1
      rw [Finset.mem_Ioc] at h
      rw [Finset.mem_range]
      omega
    · split_ifs
      · positivity
      · exact le_refl 0
  rw [hprime, eq_sub_of_add_eq hsplit]
  refine (norm_sub_le _ _).trans ?_
  linarith

/-! ### The Fourier series of `|cos|` -/

local instance : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩

lemma periodic_abs_cos : Function.Periodic (fun x : ℝ => ((|Real.cos x| : ℝ) : ℂ)) Real.pi := by
  intro x
  simp only [Real.cos_add_pi, abs_neg]

/-- `|cos|` as a continuous function on the circle of length `π`. -/
def absCos : C(AddCircle Real.pi, ℂ) where
  toFun := periodic_abs_cos.lift
  continuous_toFun := by
    have h : Continuous fun x : ℝ => ((|Real.cos x| : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp Real.continuous_cos.abs
    exact h.quotient_liftOn' _

lemma absCos_coe (x : ℝ) : absCos (x : AddCircle Real.pi) = ((|Real.cos x| : ℝ) : ℂ) := rfl

lemma exp_int_pi (n : ℤ) : Complex.exp ((n : ℂ) * ((Real.pi : ℂ) * I)) = (-1) ^ n := by
  rw [Complex.exp_int_mul, Complex.exp_pi_mul_I]

lemma exp_int_pi' (n : ℤ) : Complex.exp ((n : ℂ) * -((Real.pi : ℂ) * I)) = (-1) ^ n := by
  rw [Complex.exp_int_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg_one]

lemma fourierCoeff_absCos (n : ℤ) :
    fourierCoeff absCos n =
      (2 : ℂ) * (-1) ^ n / ((Real.pi : ℂ) * (1 - 4 * (n : ℂ) ^ 2)) := by
  rw [fourierCoeff_eq_intervalIntegral absCos n (-(Real.pi / 2))]
  have hπ := Real.pi_pos
  have e1 : -(Real.pi / 2) + Real.pi = Real.pi / 2 := by ring
  rw [e1]
  have h1 : (1 - 2 * (n : ℂ)) ≠ 0 := by
    have : (1 - 2 * n : ℤ) ≠ 0 := by omega
    exact_mod_cast this
  have h2 : (1 + 2 * (n : ℂ)) ≠ 0 := by
    have : (1 + 2 * n : ℤ) ≠ 0 := by omega
    exact_mod_cast this
  have hc1 : I * (1 - 2 * (n : ℂ)) ≠ 0 := mul_ne_zero I_ne_zero h1
  have hc2 : -I * (1 + 2 * (n : ℂ)) ≠ 0 := mul_ne_zero (neg_ne_zero.2 I_ne_zero) h2
  have hcongr : (∫ x in -(Real.pi / 2)..Real.pi / 2,
      (fourier (-n)) (x : AddCircle Real.pi) • absCos (x : AddCircle Real.pi)) =
      ∫ x in -(Real.pi / 2)..Real.pi / 2,
        (Complex.exp (I * (1 - 2 * (n : ℂ)) * x) +
          Complex.exp (-I * (1 + 2 * (n : ℂ)) * x)) / 2 := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by linarith)] at hx
    have hcos : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc hx
    have hf : (fourier (-n)) (x : AddCircle Real.pi) = Complex.exp (-(2 * (n : ℂ) * x * I)) := by
      rw [fourier_coe_apply]
      congr 1
      have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hπ.ne'
      push_cast
      field_simp
      ring
    change (fourier (-n)) (x : AddCircle Real.pi) • absCos (x : AddCircle Real.pi) = _
    rw [hf, absCos_coe, _root_.abs_of_nonneg hcos, smul_eq_mul, Complex.ofReal_cos, Complex.cos,
      mul_div_assoc', mul_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    · congr 1
      ring
    · congr 1
      ring
  rw [hcongr, intervalIntegral.integral_div, intervalIntegral.integral_add
    ((by fun_prop : Continuous fun x : ℝ => Complex.exp (I * (1 - 2 * (n : ℂ)) * x)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun x : ℝ => Complex.exp (-I * (1 + 2 * (n : ℂ)) * x)).intervalIntegrable _ _),
    integral_exp_mul_complex hc1, integral_exp_mul_complex hc2]
  have hhalf : Complex.exp ((Real.pi : ℂ) / 2 * I) = I := by
    rw [Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two, zero_add, one_mul]
  have hhalf' : Complex.exp (-((Real.pi : ℂ) / 2 * I)) = -I := by
    rw [Complex.exp_neg, hhalf, inv_I]
  have a1 : Complex.exp (I * (1 - 2 * (n : ℂ)) * ((Real.pi / 2 : ℝ) : ℂ)) = I * (-1) ^ n := by
    have e : I * (1 - 2 * (n : ℂ)) * ((Real.pi / 2 : ℝ) : ℂ) =
        (Real.pi : ℂ) / 2 * I + (n : ℂ) * -((Real.pi : ℂ) * I) := by
      push_cast
      ring
    rw [e, Complex.exp_add, hhalf, exp_int_pi']
  have a2 : Complex.exp (I * (1 - 2 * (n : ℂ)) * ((-(Real.pi / 2) : ℝ) : ℂ)) =
      -I * (-1) ^ n := by
    have e : I * (1 - 2 * (n : ℂ)) * ((-(Real.pi / 2) : ℝ) : ℂ) =
        -((Real.pi : ℂ) / 2 * I) + (n : ℂ) * ((Real.pi : ℂ) * I) := by
      push_cast
      ring
    rw [e, Complex.exp_add, hhalf', exp_int_pi]
  have a3 : Complex.exp (-I * (1 + 2 * (n : ℂ)) * ((Real.pi / 2 : ℝ) : ℂ)) = -I * (-1) ^ n := by
    have e : -I * (1 + 2 * (n : ℂ)) * ((Real.pi / 2 : ℝ) : ℂ) =
        -((Real.pi : ℂ) / 2 * I) + (n : ℂ) * -((Real.pi : ℂ) * I) := by
      push_cast
      ring
    rw [e, Complex.exp_add, hhalf', exp_int_pi']
  have a4 : Complex.exp (-I * (1 + 2 * (n : ℂ)) * ((-(Real.pi / 2) : ℝ) : ℂ)) = I * (-1) ^ n := by
    have e : -I * (1 + 2 * (n : ℂ)) * ((-(Real.pi / 2) : ℝ) : ℂ) =
        (Real.pi : ℂ) / 2 * I + (n : ℂ) * ((Real.pi : ℂ) * I) := by
      push_cast
      ring
    rw [e, Complex.exp_add, hhalf, exp_int_pi]
  rw [a1, a2, a3, a4, Complex.real_smul]
  have h4 : (1 - 4 * (n : ℂ) ^ 2) = (1 - 2 * n) * (1 + 2 * n) := by ring
  have hπc : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hπ.ne'
  have b1 : (I * (-1) ^ n - -I * (-1) ^ n) / (I * (1 - 2 * (n : ℂ))) =
      2 * (-1) ^ n / (1 - 2 * (n : ℂ)) := by
    rw [div_eq_div_iff hc1 h1]
    ring
  have b2 : (-I * (-1) ^ n - I * (-1) ^ n) / (-I * (1 + 2 * (n : ℂ))) =
      2 * (-1) ^ n / (1 + 2 * (n : ℂ)) := by
    rw [div_eq_div_iff hc2 h2]
    ring
  rw [b1, b2, h4]
  push_cast
  field_simp
  ring

lemma norm_fourierCoeff_absCos_le {n : ℤ} (hn : n ≠ 0) :
    ‖fourierCoeff absCos n‖ ≤ 1 / (n : ℝ) ^ 2 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ n ^ 2 := by
      have := mul_self_pos.2 hn
      nlinarith
    exact_mod_cast this
  have h4 : (1 - 4 * (n : ℂ) ^ 2) = ((1 - 4 * (n : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have habs : |1 - 4 * (n : ℝ) ^ 2| = 4 * (n : ℝ) ^ 2 - 1 := by
    rw [_root_.abs_of_nonpos (by linarith)]; ring
  have h1 : ‖((-1 : ℂ)) ^ n‖ = 1 := by
    rw [norm_zpow, norm_neg, norm_one, one_zpow]
  rw [fourierCoeff_absCos, norm_div, norm_mul, norm_mul, h1, mul_one, h4, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs, habs]
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [h2, div_le_div_iff₀ (mul_pos Real.pi_pos (by linarith)) (by linarith), one_mul]
  have hπ3 := Real.pi_gt_three
  have h5 : 3 * (3 * (n : ℝ) ^ 2) ≤ Real.pi * (4 * (n : ℝ) ^ 2 - 1) :=
    mul_le_mul hπ3.le (by linarith) (by positivity) Real.pi_pos.le
  nlinarith

lemma fourierCoeff_absCos_zero : fourierCoeff absCos 0 = ((2 / Real.pi : ℝ) : ℂ) := by
  rw [fourierCoeff_absCos]
  push_cast
  ring

lemma summable_fourierCoeff_absCos : Summable (fourierCoeff absCos) := by
  have h2 : Summable fun n : ℤ => 1 / (n : ℝ) ^ 2 :=
    Real.summable_one_div_int_pow.2 (by norm_num)
  have h0 : Summable fun n : ℤ => if n = 0 then ‖fourierCoeff absCos 0‖ else 0 :=
    summable_of_ne_finset_zero (s := {0}) fun n hn => by
      rw [if_neg (by simpa using hn)]
  refine Summable.of_norm_bounded _ (h2.add h0) fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · rw [if_pos rfl]
    simp
  · rw [if_neg hn, add_zero]
    exact norm_fourierCoeff_absCos_le hn

lemma hasSum_abs_cos (x : ℝ) :
    HasSum (fun n : ℤ => fourierCoeff absCos n * Complex.exp (2 * (n : ℂ) * (x : ℂ) * I))
      ((|Real.cos x| : ℝ) : ℂ) := by
  have h := has_pointwise_sum_fourier_series_of_summable summable_fourierCoeff_absCos
    (x : AddCircle Real.pi)
  rw [absCos_coe] at h
  refine h.congr_fun fun n => ?_
  rw [smul_eq_mul, fourier_coe_apply]
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  congr 2
  field_simp
  ring

/-! ### Assembly -/

/-- **MRT (A.5), moderate shifts.** -/
theorem cosine_segment : CosineSegmentStatement := by
  obtain ⟨C₂, hC₂, hZ⟩ := prime_cpow_sum_bound
  obtain ⟨CM, hCM, hM⟩ := Selberg.mertens_prime_reciprocal_interval
  have hAs : Summable fun n : ℤ => |(n : ℝ)| ^ (-(3 / 2 : ℝ)) :=
    Real.summable_abs_int_rpow (by norm_num)
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ∑' n : ℤ, |(n : ℝ)| ^ (-(3 / 2 : ℝ)) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by
    rw [hA]
    exact tsum_nonneg fun n => Real.rpow_nonneg (abs_nonneg _) _
  refine ⟨CM + (C₂ + 2) * A, Real.exp (2 ^ 32), ?_⟩
  intro ε X β hε hε4 hX hβ1 hβ2
  have hX0 : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hX
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = Real.log X := ⟨_, rfl⟩
  have hθbig : (2 : ℝ) ^ 32 ≤ θ := by
    rw [hθ, Real.le_log_iff_exp_le hX0]
    exact hX
  rw [← hθ] at hβ1 hβ2 ⊢
  have hθ2 : (2 : ℝ) ≤ θ := le_trans (by norm_num) hθbig
  have hθ1 : (1 : ℝ) ≤ θ := by linarith
  have hθpos : 0 < θ := by linarith
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = θ ^ ((2 : ℝ) / 3 + ε) := ⟨_, rfl⟩
  rw [← hlam]
  have hlam1 : 1 ≤ lam := by
    rw [hlam]; exact Real.one_le_rpow hθ1 (by linarith)
  have hlamθ : lam ≤ θ := by
    rw [hlam]
    refine (Real.rpow_le_rpow_of_exponent_le hθ1 (show (2 : ℝ) / 3 + ε ≤ 1 by linarith)).trans ?_
    rw [Real.rpow_one]
  have hlamhalf : θ ^ ((1 : ℝ) / 2) ≤ lam := by
    rw [hlam]; exact Real.rpow_le_rpow_of_exponent_le hθ1 (by linarith)
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = Real.exp lam := ⟨_, rfl⟩
  rw [← hY]
  have hY0 : 0 < Y := by rw [hY]; exact Real.exp_pos _
  have hlogY : Real.log Y = lam := by rw [hY, Real.log_exp]
  have hYX : Y ≤ X := by
    rw [hY, ← Real.exp_log hX0, Real.exp_le_exp, ← hθ]
    exact hlamθ
  have hY2 : 2 ≤ Y := by
    rw [hY]
    have h1 := Real.add_one_le_exp lam
    linarith
  obtain ⟨S, hS⟩ : ∃ S : Finset ℕ, S = (Finset.Ioc ⌊Y⌋₊ ⌊X⌋₊).filter Nat.Prime := ⟨_, rfl⟩
  rw [← hS]
  have hSp : ∀ p ∈ S, p.Prime := fun p hp => by
    rw [hS] at hp
    exact (Finset.mem_filter.1 hp).2
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = ∑ p ∈ S, (1 : ℝ) / p := ⟨_, rfl⟩
  have hH0 : 0 ≤ H := by
    rw [hH]; exact Finset.sum_nonneg fun p _ => by positivity
  have hHM : Real.log (θ / lam) - CM ≤ H := by
    have h := hM Y X hY2 hYX
    rw [← hS, ← hH, hlogY, ← hθ] at h
    have h1 := (abs_le.1 h).1
    have h2 : CM / lam ≤ CM := div_le_self hCM.le hlam1
    linarith
  have hHX : H ≤ 2 * θ := by
    have h1 : H ≤ ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (1 : ℝ) / n := by
      rw [hH]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => by positivity)
      intro p hp
      have hpp := hSp p hp
      rw [hS] at hp
      have h := (Finset.mem_filter.1 hp).1
      rw [Finset.mem_Ioc] at h
      rw [Finset.mem_Icc]
      exact ⟨hpp.one_lt.le, h.2⟩
    have h2 : ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (1 : ℝ) / n = (harmonic ⌊X⌋₊ : ℝ) := by
      rw [harmonic_eq_sum_Icc]
      push_cast
      simp only [one_div]
    have h3 := harmonic_le_one_add_log ⌊X⌋₊
    have h4 : Real.log ⌊X⌋₊ ≤ θ := by
      have hX1 : 1 ≤ X := by
        have h5 := Real.add_one_le_exp ((2 : ℝ) ^ 32)
        have h6 : (0 : ℝ) ≤ 2 ^ 32 := by positivity
        linarith
      have h7 : (0 : ℝ) < ⌊X⌋₊ := by
        exact_mod_cast Nat.floor_pos.2 hX1
      rw [hθ]
      exact Real.log_le_log h7 (Nat.floor_le hX0.le)
    linarith
  -- the Fourier expansion of the cosine sum
  obtain ⟨Z, hZdef⟩ : ∃ Z : ℤ → ℂ, Z = fun n : ℤ =>
      ∑ p ∈ S, (p : ℂ) ^ (-(((1 : ℝ) : ℂ) + ((-2 * (n : ℝ) * β : ℝ) : ℂ) * I)) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = ∑ p ∈ S, |Real.cos (β * Real.log p)| / p := ⟨_, rfl⟩
  have hsum : HasSum (fun n : ℤ => fourierCoeff absCos n * Z n) (T : ℂ) := by
    have h := hasSum_sum (s := S) (f := fun (p : ℕ) (n : ℤ) => fourierCoeff absCos n *
        Complex.exp (2 * (n : ℂ) * ((β * Real.log p : ℝ) : ℂ) * I) * (((1 : ℝ) / p : ℝ) : ℂ))
      (a := fun p : ℕ => ((|Real.cos (β * Real.log p)| : ℝ) : ℂ) * (((1 : ℝ) / p : ℝ) : ℂ))
      (fun p _ => (hasSum_abs_cos (β * Real.log p)).mul_right _)
    have e1 : (∑ p ∈ S, ((|Real.cos (β * Real.log p)| : ℝ) : ℂ) * (((1 : ℝ) / p : ℝ) : ℂ)) =
        (T : ℂ) := by
      rw [hT, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Complex.ofReal_mul]
      congr 1
      ring
    rw [e1] at h
    refine h.congr_fun fun n => ?_
    rw [hZdef]
    simp only
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp0 : p ≠ 0 := (hSp p hp).ne_zero
    have hpc : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp0
    have e2 : (p : ℂ) ^ (-(((1 : ℝ) : ℂ) + ((-2 * (n : ℝ) * β : ℝ) : ℂ) * I)) =
        Complex.exp (2 * (n : ℂ) * ((β * Real.log p : ℝ) : ℂ) * I) *
          (((1 : ℝ) / p : ℝ) : ℂ) := by
      have e3 : -(((1 : ℝ) : ℂ) + ((-2 * (n : ℝ) * β : ℝ) : ℂ) * I) =
          (-1 : ℂ) + 2 * (n : ℂ) * (β : ℂ) * I := by
        push_cast
        ring
      rw [e3, Complex.cpow_add _ _ hpc, Complex.cpow_neg_one, mul_comm]
      congr 1
      · rw [Complex.cpow_def_of_ne_zero hpc, ← Complex.natCast_log]
        congr 1
        push_cast
        ring
      · push_cast
        rw [one_div]
    rw [e2]
    exact (mul_assoc _ _ _).symm
  have hZ0 : Z 0 = (H : ℂ) := by
    rw [hZdef, hH, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have e : -(((1 : ℝ) : ℂ) + ((-2 * ((0 : ℤ) : ℝ) * β : ℝ) : ℂ) * I) = (-1 : ℂ) := by
      push_cast
      ring
    rw [e, Complex.cpow_neg_one]
    push_cast
    rw [one_div]
  -- the frequencies
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = ⌈θ ^ 2⌉₊ := ⟨_, rfl⟩
  have hKge : θ ^ 2 ≤ K := by rw [hK]; exact Nat.le_ceil _
  have hKle : (K : ℝ) ≤ θ ^ 2 + 1 := by
    rw [hK]; exact (Nat.ceil_lt_add_one (by positivity)).le
  have hterm : ∀ n : ℤ, n ≠ 0 → ‖fourierCoeff absCos n * Z n‖ ≤
      (C₂ + 2) * |(n : ℝ)| ^ (-(3 / 2 : ℝ)) := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by
      have : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
      exact_mod_cast this
    have hnpos : (0 : ℝ) < |(n : ℝ)| := by linarith
    have hsq : (n : ℝ) ^ 2 = |(n : ℝ)| ^ (2 : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, _root_.sq_abs]
    have hdec : 1 / (n : ℝ) ^ 2 ≤ |(n : ℝ)| ^ (-(3 / 2 : ℝ)) := by
      rw [hsq, one_div, ← Real.rpow_neg hnpos.le]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    have hc := norm_fourierCoeff_absCos_le hn
    have hr0 : 0 ≤ |(n : ℝ)| ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hnpos.le _
    rw [norm_mul]
    by_cases hnK : |(n : ℝ)| ≤ K
    · have hτ1 : 2 ≤ |(-2 * (n : ℝ) * β)| := by
        have e : |(-2 * (n : ℝ) * β)| = 2 * |(n : ℝ)| * |β| := by
          rw [_root_.abs_mul, _root_.abs_mul, _root_.abs_neg, _root_.abs_two]
        have h4 : (4 : ℝ) ≤ θ ^ ((1 : ℝ) / 16) := by
          have h5 : ((2 : ℝ) ^ 32) ^ ((1 : ℝ) / 16) = 4 := by
            rw [← Real.rpow_natCast (2 : ℝ) 32, ← Real.rpow_mul (by norm_num)]
            norm_num
          rw [← h5]
          exact Real.rpow_le_rpow (by positivity) hθbig (by norm_num)
        have h6 : 1 ≤ |β| := by linarith
        rw [e]
        have h7 : 1 * 1 ≤ |(n : ℝ)| * |β| := mul_le_mul hn1 h6 zero_le_one hnpos.le
        linarith
      have hτ2 : |(-2 * (n : ℝ) * β)| + 4 ≤ θ ^ 24 := by
        have e : |(-2 * (n : ℝ) * β)| = |(n : ℝ)| * (2 * |β|) := by
          rw [_root_.abs_mul, _root_.abs_mul, _root_.abs_neg, _root_.abs_two]
          ring
        have h1 : |(n : ℝ)| * (2 * |β|) ≤ (θ ^ 2 + 1) * θ ^ 20 :=
          mul_le_mul (hnK.trans hKle) (by linarith) (by positivity) (by positivity)
        have h2 : (θ ^ 2 + 1) * θ ^ 20 = θ ^ 22 + θ ^ 20 := by ring
        have h3 : θ ^ 20 ≤ θ ^ 22 := pow_le_pow_right₀ hθ1 (by norm_num)
        have h4 : (4 : ℝ) ≤ θ ^ 22 := by
          have : (2 : ℝ) ^ 2 ≤ θ ^ 22 :=
            (pow_le_pow_left₀ (by norm_num) hθ2 2).trans (pow_le_pow_right₀ hθ1 (by norm_num))
          linarith
        have h5 : 3 * θ ^ 22 ≤ θ ^ 24 := by
          have h6 : (3 : ℝ) ≤ θ ^ 2 := by nlinarith
          have h7 : θ ^ 24 = θ ^ 2 * θ ^ 22 := by ring
          rw [h7]
          exact mul_le_mul_of_nonneg_right h6 (by positivity)
        rw [e]
        linarith
      have hlogτ : Real.log (|(-2 * (n : ℝ) * β)| + 4) ≤ 24 * Real.log (Real.log X) := by
        rw [← hθ]
        refine (Real.log_le_log (by positivity) hτ2).trans_eq ?_
        rw [Real.log_pow]
        norm_num
      have hZb := hZ X Y (-2 * (n : ℝ) * β) hY0 hYX (by rw [hlogY]; exact hlam1)
        (by rw [hlogY, ← hθ]; exact hlamhalf) hτ1 hlogτ
      rw [← hS] at hZb
      have hZn : ‖Z n‖ ≤ C₂ := by rw [hZdef]; exact hZb
      calc ‖fourierCoeff absCos n‖ * ‖Z n‖ ≤ |(n : ℝ)| ^ (-(3 / 2 : ℝ)) * C₂ :=
            mul_le_mul (hc.trans hdec) hZn (norm_nonneg _) hr0
        _ ≤ (C₂ + 2) * |(n : ℝ)| ^ (-(3 / 2 : ℝ)) := by nlinarith
    · have hZH : ‖Z n‖ ≤ H := by
        rw [hZdef, hH]
        refine norm_sum_le_of_le _ fun p hp => le_of_eq ?_
        rw [norm_natCast_cpow' (hSp p hp).ne_zero]
        have e : (-(((1 : ℝ) : ℂ) + ((-2 * (n : ℝ) * β : ℝ) : ℂ) * I)).re = -1 := by simp
        rw [e, Real.rpow_neg_one, one_div]
      have hθn : θ ^ 2 ≤ |(n : ℝ)| := hKge.trans (not_le.1 hnK).le
      have hθn' : θ ≤ |(n : ℝ)| ^ ((1 : ℝ) / 2) := by
        have h1 := Real.rpow_le_rpow (by positivity) hθn (show (0 : ℝ) ≤ 1 / 2 by norm_num)
        have h2 : (θ ^ 2) ^ ((1 : ℝ) / 2) = θ := by
          rw [← Real.rpow_natCast θ 2, ← Real.rpow_mul hθpos.le]
          norm_num
        rwa [h2] at h1
      have hdec' : 1 / (n : ℝ) ^ 2 * H ≤ 2 * |(n : ℝ)| ^ (-(3 / 2 : ℝ)) := by
        have h1 : H ≤ 2 * |(n : ℝ)| ^ ((1 : ℝ) / 2) := by linarith
        have h2 : 1 / (n : ℝ) ^ 2 * (2 * |(n : ℝ)| ^ ((1 : ℝ) / 2)) =
            2 * |(n : ℝ)| ^ (-(3 / 2 : ℝ)) := by
          have h3 : (|(n : ℝ)| ^ (2 : ℝ))⁻¹ * |(n : ℝ)| ^ ((1 : ℝ) / 2) =
              |(n : ℝ)| ^ (-(3 / 2 : ℝ)) := by
            rw [← Real.rpow_neg hnpos.le, ← Real.rpow_add hnpos]
            norm_num
          rw [hsq, one_div, ← h3]
          ring
        refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq h2
      calc ‖fourierCoeff absCos n‖ * ‖Z n‖ ≤ 1 / (n : ℝ) ^ 2 * H :=
            mul_le_mul hc hZH (norm_nonneg _) (by positivity)
        _ ≤ (C₂ + 2) * |(n : ℝ)| ^ (-(3 / 2 : ℝ)) :=
            hdec'.trans (mul_le_mul_of_nonneg_right (by linarith) hr0)
  have hTH : T - 2 / Real.pi * H ≤ (C₂ + 2) * A := by
    have h0 : HasSum (fun n : ℤ => if n = 0 then fourierCoeff absCos 0 * Z 0 else 0)
        (fourierCoeff absCos 0 * Z 0) := hasSum_ite_eq 0 _
    have h1 := hsum.sub h0
    have h2 : HasSum (fun n : ℤ => (C₂ + 2) * |(n : ℝ)| ^ (-(3 / 2 : ℝ))) ((C₂ + 2) * A) := by
      rw [hA]; exact hAs.hasSum.mul_left _
    have hle : ∀ n : ℤ, ‖fourierCoeff absCos n * Z n -
        (if n = 0 then fourierCoeff absCos 0 * Z 0 else 0)‖ ≤
        (C₂ + 2) * |(n : ℝ)| ^ (-(3 / 2 : ℝ)) := by
      intro n
      rcases eq_or_ne n 0 with rfl | hn
      · rw [if_pos rfl, sub_self, norm_zero]
        exact mul_nonneg (by linarith) (Real.rpow_nonneg (abs_nonneg _) _)
      · rw [if_neg hn, sub_zero]
        exact hterm n hn
    have h3 := tsum_of_norm_bounded h2 hle
    rw [h1.tsum_eq, fourierCoeff_absCos_zero, hZ0] at h3
    have e : (T : ℂ) - ((2 / Real.pi : ℝ) : ℂ) * (H : ℂ) =
        ((T - 2 / Real.pi * H : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs] at h3
    exact (le_abs_self _).trans h3
  -- conclusion
  have hgoal : ∑ p ∈ S, (1 - |Real.cos (β * Real.log p)|) / (p : ℝ) = H - T := by
    rw [hH, hT, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => sub_div _ _ _
  rw [hgoal]
  have hπ3 := Real.pi_gt_three
  have hρ0 : 0 ≤ 1 - 2 / Real.pi := by
    have : 2 / Real.pi ≤ 1 := by rw [div_le_one Real.pi_pos]; linarith
    linarith
  have hρ1 : 1 - 2 / Real.pi ≤ 1 := by
    have : 0 ≤ 2 / Real.pi := by positivity
    linarith
  have h5 := mul_le_mul_of_nonneg_left hHM hρ0
  have h6 : (1 - 2 / Real.pi) * CM ≤ CM := mul_le_of_le_one_left hCM.le hρ1
  have h7 : (1 - 2 / Real.pi) * H = H - 2 / Real.pi * H := by ring
  rw [mul_sub] at h5
  linarith

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux
