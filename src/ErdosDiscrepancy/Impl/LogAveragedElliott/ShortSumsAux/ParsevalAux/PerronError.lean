import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.ParsevalAux.Core

/-!
# Truncated Perron formula for the averaged short sum (MR Lemma 14)

`perron_error_bound` compares `perronIntegral` with `shortAvg` when neither `x` nor `x + h` is an
integer: an error bound for every `T ≥ 1`, and convergence as `T → ∞`.

The bound has an extra `1 / h` beside `X (1 + log 4X) / (h T)`. It cannot be removed:
`perron_error_uniform_false` shows that no bound `C X (1 + log 4X) / (h T)` holds uniformly in
non-integral `x`, `x + h`.
-/

noncomputable section
open scoped BigOperators Classical Topology
open MeasureTheory Filter

namespace ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.ParsevalAux

private lemma pe_ne (t : ℝ) : (1 : ℂ) + (t : ℂ) * Complex.I ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

private lemma pe_cont {y : ℝ} (hy : 0 < y) : Continuous fun t : ℝ =>
    (y : ℂ) ^ (1 + (t : ℂ) * Complex.I) / (1 + (t : ℂ) * Complex.I) := by
  refine Continuous.div (Continuous.const_cpow (by fun_prop)
    (Or.inl (Complex.ofReal_ne_zero.2 hy.ne'))) (by fun_prop) pe_ne

private lemma pe_perronIntegral (a : ℕ → ℂ) (X h T x : ℝ) (hX : 1 ≤ X) (hx : 0 < x)
    (hxh : 0 < x + h) :
    perronIntegral a X h T x = (h : ℂ)⁻¹ *
      ∑ n ∈ Finset.Icc ⌊X⌋₊ ⌊4 * X⌋₊,
        a n * (perronJ T ((x + h) / n) - perronJ T (x / n)) := by
  have hn0 : ∀ n ∈ Finset.Icc ⌊X⌋₊ ⌊4 * X⌋₊, (0 : ℝ) < n := by
    intro n hn
    have h1 : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by exact_mod_cast hX)
    exact_mod_cast lt_of_lt_of_le one_pos (h1.trans (Finset.mem_Icc.1 hn).1)
  have hsplit : ∀ y : ℝ, 0 ≤ y → ∀ n : ℕ, (0 : ℝ) < n → ∀ s : ℂ,
      ((y / n : ℝ) : ℂ) ^ s = (y : ℂ) ^ s / (n : ℂ) ^ s := by
    intro y hy n hn s
    have h1 : (y : ℂ) = ((y / n : ℝ) : ℂ) * ((n : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, div_mul_cancel₀ y hn.ne']
    have h2 : (n : ℂ) ^ s ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]
      exact fun h => (Nat.cast_ne_zero.2 (by exact_mod_cast hn.ne')) h.1
    rw [eq_div_iff h2, h1, Complex.mul_cpow_ofReal_nonneg (div_nonneg hy hn.le) hn.le,
      Complex.ofReal_natCast]
  have hint : ∀ n ∈ Finset.Icc ⌊X⌋₊ ⌊4 * X⌋₊, IntervalIntegrable (fun t : ℝ =>
      (((x + h) / n : ℝ) : ℂ) ^ (1 + (t : ℂ) * Complex.I) / (1 + (t : ℂ) * Complex.I)) volume
      (-T) T := fun n hn =>
    (pe_cont (div_pos hxh (hn0 n hn))).intervalIntegrable _ _
  have hint' : ∀ n ∈ Finset.Icc ⌊X⌋₊ ⌊4 * X⌋₊, IntervalIntegrable (fun t : ℝ =>
      ((x / n : ℝ) : ℂ) ^ (1 + (t : ℂ) * Complex.I) / (1 + (t : ℂ) * Complex.I)) volume
      (-T) T := fun n hn => (pe_cont (div_pos hx (hn0 n hn))).intervalIntegrable _ _
  have hI : (∫ t in (-T)..T, APoly a X t *
        ((((x + h : ℝ) : ℂ) ^ (1 + (t : ℂ) * Complex.I) -
          (x : ℂ) ^ (1 + (t : ℂ) * Complex.I)) / ((h : ℂ) * (1 + (t : ℂ) * Complex.I)))) =
      ∑ n ∈ Finset.Icc ⌊X⌋₊ ⌊4 * X⌋₊, ((h : ℂ)⁻¹ * a n) *
        ((∫ t in (-T)..T, (((x + h) / n : ℝ) : ℂ) ^ (1 + (t : ℂ) * Complex.I) /
            (1 + (t : ℂ) * Complex.I)) -
          ∫ t in (-T)..T, ((x / n : ℝ) : ℂ) ^ (1 + (t : ℂ) * Complex.I) /
            (1 + (t : ℂ) * Complex.I)) := by
    have h1 : ∀ n ∈ Finset.Icc ⌊X⌋₊ ⌊4 * X⌋₊, ((h : ℂ)⁻¹ * a n) *
        ((∫ t in (-T)..T, (((x + h) / n : ℝ) : ℂ) ^ (1 + (t : ℂ) * Complex.I) /
            (1 + (t : ℂ) * Complex.I)) -
          ∫ t in (-T)..T, ((x / n : ℝ) : ℂ) ^ (1 + (t : ℂ) * Complex.I) /
            (1 + (t : ℂ) * Complex.I)) =
        ∫ t in (-T)..T, ((h : ℂ)⁻¹ * a n) *
          ((((x + h) / n : ℝ) : ℂ) ^ (1 + (t : ℂ) * Complex.I) / (1 + (t : ℂ) * Complex.I) -
            ((x / n : ℝ) : ℂ) ^ (1 + (t : ℂ) * Complex.I) / (1 + (t : ℂ) * Complex.I)) := by
      intro n hn
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (hint n hn)
        (hint' n hn)]
    rw [Finset.sum_congr rfl h1, ← intervalIntegral.integral_finset_sum
      (fun n hn => ((hint n hn).sub (hint' n hn)).const_mul _)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    dsimp only
    rw [APoly, dPoly, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [hsplit (x + h) hxh.le n (hn0 n hn), hsplit x hx.le n (hn0 n hn)]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  unfold perronIntegral
  rw [hI, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  unfold perronJ
  ring

private lemma pe_J_log : ∀ T : ℝ, ∃ F : ℝ → ℂ, Continuous F ∧
    ∀ y : ℝ, 0 < y → perronJ T y = F (Real.log y) := by
  intro T
  refine ⟨fun u => (1 / (2 * (Real.pi : ℂ))) * ∫ t in (-T)..T,
    Complex.exp ((u : ℂ) * (1 + (t : ℂ) * Complex.I)) / (1 + (t : ℂ) * Complex.I), ?_, ?_⟩
  · refine continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _)
    exact Continuous.div (by fun_prop) (by fun_prop) (fun p => pe_ne p.2)
  · intro y hy
    unfold perronJ
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    dsimp only
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hy.ne'),
      ← Complex.ofReal_log hy.le]

/-- The bound `‖perronIntegral - shortAvg‖ ≤ C X (1 + log 4X) / (h T)`, uniform over
non-integral `x` and `x + h`, is false: as `x` decreases to an integer the difference stays
close to `1 / 2`. -/
theorem perron_error_uniform_false :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ (X h T x : ℝ) (a : ℕ → ℂ), 10 ≤ X → 1 ≤ h → h ≤ X → 1 ≤ T →
      X ≤ x → x ≤ 2 * X → (∀ n, ‖a n‖ ≤ 1) → (∀ n : ℕ, x ≠ n) → (∀ n : ℕ, x + h ≠ n) →
      ‖perronIntegral a X h T x - shortAvg a h x‖ ≤
        C * (X * (1 + Real.log (4 * X))) / (h * T) := by
  rintro ⟨C, hC, H⟩
  obtain ⟨C₀, hC₀, hbound⟩ := Selberg.perron_kernel_bound
  have hl40 : 0 < Real.log (4 * 10) := Real.log_pos (by norm_num)
  have hL : 0 < Real.log (16 / 15) := Real.log_pos (by norm_num)
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = C * (10 * (1 + Real.log (4 * 10))) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = C₀ * (16 / 15) / Real.log (16 / 15) := ⟨_, rfl⟩
  have hA0 : 0 < A := hA ▸ mul_pos hC (mul_pos (by norm_num) (by linarith only [hl40]))
  have hB0 : 0 ≤ B := hB ▸ div_nonneg (mul_nonneg hC₀ (by norm_num)) hL.le
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 4 * (A + B + 1) + 1 := ⟨_, rfl⟩
  have hT1 : 1 ≤ T := by linarith only [hT, hA0, hB0]
  have hT0 : 0 < T := by linarith
  obtain ⟨a, ha15⟩ : ∃ a : ℕ → ℂ, a = fun n => if n = 15 then 1 else 0 := ⟨_, rfl⟩
  have ha : ∀ n, ‖a n‖ ≤ 1 := by
    intro n
    rw [ha15]
    dsimp only
    split_ifs <;> simp
  obtain ⟨F, hF, hJF⟩ := pe_J_log T
  have h40 : ⌊(4 : ℝ) * 10⌋₊ = 40 := by
    rw [show (4 : ℝ) * 10 = ((40 : ℕ) : ℝ) by norm_num, Nat.floor_natCast]
  have h10 : ⌊(10 : ℝ)⌋₊ = 10 := by norm_num
  have hdiff : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      ‖F (Real.log ((16 + ε) / 15)) - F (Real.log ((15 + ε) / 15))‖ ≤
        C * (10 * (1 + Real.log (4 * 10))) / T := by
    intro ε hε
    obtain ⟨h0, h1⟩ := hε
    have hnot : ∀ (m : ℕ), ∀ n : ℕ, (m : ℝ) + ε ≠ n := by
      intro m n hmn
      have h2 : (m : ℝ) < n := by linarith
      have h3 : (n : ℝ) < m + 1 := by linarith
      have h4 : m < n := by exact_mod_cast h2
      have h5 : n < m + 1 := by exact_mod_cast h3
      omega
    have h := H 10 1 T (15 + ε) a le_rfl le_rfl (by norm_num) hT1 (by linarith) (by linarith) ha
      (fun n => by exact_mod_cast hnot 15 n)
      (fun n => by
        have := hnot 16 n
        rwa [show (15 : ℝ) + ε + 1 = ((16 : ℕ) : ℝ) + ε by push_cast; ring])
    have hP : perronIntegral a 10 1 T (15 + ε) =
        perronJ T ((16 + ε) / 15) - perronJ T ((15 + ε) / 15) := by
      rw [pe_perronIntegral a 10 1 T (15 + ε) (by norm_num) (by linarith) (by linarith),
        h10, h40, Finset.sum_eq_single 15]
      · rw [show a 15 = 1 by rw [ha15]; exact if_pos rfl,
          show (15 : ℝ) + ε + 1 = 16 + ε by ring]
        simp
      · intro b _ hb
        rw [show a b = 0 by rw [ha15]; exact if_neg hb, zero_mul]
      · intro h15
        exact absurd (Finset.mem_Icc.2 (by omega : 10 ≤ 15 ∧ 15 ≤ 40)) h15
    have hS : shortAvg a 1 (15 + ε) = 0 := by
      have e1 : ⌊(15 : ℝ) + ε⌋₊ = 15 := by
        rw [Nat.floor_eq_iff (by linarith)]
        push_cast
        constructor <;> linarith
      have e2 : ⌊(15 : ℝ) + ε + 1⌋₊ = 16 := by
        rw [Nat.floor_eq_iff (by linarith)]
        push_cast
        constructor <;> linarith
      have e3 : a 16 = 0 := by rw [ha15]; exact if_neg (by norm_num)
      unfold shortAvg shortSum
      rw [e1, e2, show Finset.Ioc 15 16 = {16} from rfl, Finset.sum_singleton, e3, mul_zero]
    rw [hP, hS, sub_zero, one_mul, hJF _ (div_pos (by linarith) (by norm_num)),
      hJF _ (div_pos (by linarith) (by norm_num))] at h
    exact h
  have hlim : Tendsto (fun ε : ℝ =>
      ‖F (Real.log ((16 + ε) / 15)) - F (Real.log ((15 + ε) / 15))‖) (𝓝[>] 0)
      (𝓝 ‖F (Real.log (16 / 15)) - F (Real.log 1)‖) := by
    have h1 : ∀ c : ℝ, 0 < c → ContinuousAt (fun ε : ℝ => F (Real.log ((c + ε) / 15))) 0 := by
      intro c hc
      refine hF.continuousAt.comp (ContinuousAt.log ?_ ?_)
      · fun_prop
      · rw [add_zero]; exact (div_pos hc (by norm_num)).ne'
    have h2 := ((h1 16 (by norm_num)).sub (h1 15 (by norm_num))).norm
    have h3 := h2.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simp only [Pi.sub_apply, add_zero] at h3
    rwa [show (15 : ℝ) / 15 = 1 by norm_num] at h3
  have hle : ‖F (Real.log (16 / 15)) - F (Real.log 1)‖ ≤
      C * (10 * (1 + Real.log (4 * 10))) / T :=
    le_of_tendsto hlim (Filter.mem_of_superset (Ioo_mem_nhdsGT one_pos) hdiff)
  rw [← hJF _ (by norm_num : (0 : ℝ) < 16 / 15), ← hJF _ one_pos] at hle
  have hbig : ‖perronJ T (16 / 15) - 1‖ ≤ C₀ * (16 / 15) / Real.log (16 / 15) / T := by
    have h := hbound (16 / 15) 1 T (by norm_num) (by norm_num) one_pos hT0
    have h' : ‖perronJ T (16 / 15) - 1‖ ≤
        C₀ * (16 / 15) * min 1 (1 / (T * |Real.log (16 / 15)|)) := by
      have e : (if (1 : ℝ) < 16 / 15 then (1 : ℂ) else 0) = 1 := if_pos (by norm_num)
      rw [← e]
      simpa [perronJ, Real.rpow_one] using h
    refine h'.trans ((mul_le_mul_of_nonneg_left (min_le_right _ _)
      (mul_nonneg hC₀ (by norm_num))).trans (le_of_eq ?_))
    rw [abs_of_pos hL, mul_one_div, div_div, mul_comm T]
  have hone : ‖perronJ T 1 - 1 / 2‖ ≤ 1 / T := by
    have hat := Selberg.perron_kernel_at_one 1 T one_pos hT0
    have hperron : perronJ T 1 = (1 / (2 * (Real.pi : ℂ))) *
        (∫ t in (-T)..T, (1 / ((1 : ℂ) + (t : ℂ) * Complex.I))) := by
      simp [perronJ]
    rw [hperron]
    simpa using hat
  have hhalf : (1 : ℝ) / 2 ≤ ‖perronJ T (16 / 15) - perronJ T 1‖ +
      ‖perronJ T (16 / 15) - 1‖ + ‖perronJ T 1 - 1 / 2‖ := by
    have h1 : (1 / 2 : ℂ) = -(perronJ T (16 / 15) - 1) + (perronJ T (16 / 15) - perronJ T 1) +
        (perronJ T 1 - 1 / 2) := by ring
    have h2 := congrArg (fun z : ℂ => ‖z‖) h1
    have h3 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    dsimp only at h2
    rw [h3] at h2
    rw [h2]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) le_rfl).trans (le_of_eq ?_)
    rw [norm_neg]
    ring
  rw [← hA] at hle
  rw [← hB] at hbig
  have hsum : (1 : ℝ) / 2 ≤ (A + B + 1) / T := by
    have e : (A + B + 1) / T = A / T + B / T + 1 / T := by ring
    rw [e]
    exact hhalf.trans (add_le_add (add_le_add hle hbig) hone)
  rw [le_div_iff₀ hT0] at hsum
  linarith only [hsum, hT, hA0, hB0]

/-- Truncated Perron formula error for the averaged short sum. -/
def PerronErrorStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (X h x : ℝ) (a : ℕ → ℂ), 10 ≤ X → 1 ≤ h → h ≤ X →
    X ≤ x → x ≤ 2 * X → (∀ n, ‖a n‖ ≤ 1) → (∀ n : ℕ, x ≠ n) → (∀ n : ℕ, x + h ≠ n) →
    (∀ T : ℝ, 1 ≤ T → ‖perronIntegral a X h T x - shortAvg a h x‖ ≤
        C * (X * (1 + Real.log (4 * X)) / T + 1) / h) ∧
    Tendsto (fun T => perronIntegral a X h T x) atTop (𝓝 (shortAvg a h x))

private lemma pe_log_gap {y n M : ℝ} (hy : 0 < y) (hn : 0 < n) (hyM : y ≤ M) (hnM : n ≤ M) :
    |y - n| / M ≤ |Real.log (y / n)| := by
  have key : ∀ a b : ℝ, 0 < b → b ≤ a → a ≤ M → (a - b) / M ≤ Real.log (a / b) := by
    intro a b hb hab haM
    have ha : 0 < a := lt_of_lt_of_le hb hab
    have h1 := Real.one_sub_inv_le_log_of_pos (div_pos ha hb)
    have h2 : 1 - (a / b)⁻¹ = (a - b) / a := by
      rw [inv_div]; field_simp
    rw [h2] at h1
    exact (div_le_div_of_nonneg_left (by linarith) ha haM).trans h1
  rcases le_total n y with h | h
  · rw [abs_of_nonneg (by linarith : 0 ≤ y - n)]
    exact (key y n hn h hyM).trans (le_abs_self _)
  · rw [abs_of_nonpos (by linarith : y - n ≤ 0), neg_sub]
    refine (key n y hy h hnM).trans ?_
    rw [show n / y = (y / n)⁻¹ by rw [inv_div], Real.log_inv]
    exact neg_le_abs _

private lemma pe_recip_sum (s : Finset ℕ) (N : ℕ) (d : ℕ → ℕ)
    (hd : ∀ n ∈ s, d n ∈ Finset.Icc 1 N) (hinj : Set.InjOn d s) :
    ∑ n ∈ s, (1 : ℝ) / (d n : ℝ) ≤ 1 + Real.log N := by
  have h1 : ∑ n ∈ s, (1 : ℝ) / (d n : ℝ) = ∑ k ∈ s.image d, (1 : ℝ) / (k : ℝ) :=
    (Finset.sum_image (f := fun k : ℕ => (1 : ℝ) / (k : ℝ))
      (fun a ha b hb h => hinj ha hb h)).symm
  have h2 : ∑ k ∈ s.image d, (1 : ℝ) / (k : ℝ) ≤ ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.2 hd)
      (fun k _ _ => div_nonneg zero_le_one (Nat.cast_nonneg k))
  have h3 : ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) = (harmonic N : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    exact Finset.sum_congr rfl fun k _ => by rw [one_div]
  rw [h1]
  exact h2.trans (h3 ▸ harmonic_le_one_add_log N)

private lemma pe_E {X y T : ℝ} (hX : 10 ≤ X) (hy1 : X ≤ y) (hy2 : y ≤ 3 * X) (hT : 0 < T) :
    ∑ n ∈ Finset.Icc ⌊X⌋₊ ⌊4 * X⌋₊, y / n * min 1 (1 / (T * |Real.log (y / n)|)) ≤
      32 * (X * (1 + Real.log (4 * X)) / T + 1) := by
  have hX0 : 0 < X := by linarith
  have hy0 : 0 < y := by linarith
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌊y⌋₊ := ⟨_, rfl⟩
  have hm1 : (m : ℝ) ≤ y := hm ▸ Nat.floor_le hy0.le
  have hm2 : y < m + 1 := hm ▸ Nat.lt_floor_add_one y
  have hnS : ∀ n ∈ Finset.Icc ⌊X⌋₊ ⌊4 * X⌋₊,
      (0 : ℝ) < n ∧ (n : ℝ) ≤ 4 * X ∧ y / n ≤ 4 := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have h1 : X - 1 < (⌊X⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one X
      linarith
    have h2 : (⌊X⌋₊ : ℝ) ≤ n := by exact_mod_cast hn.1
    have h3 : (n : ℝ) ≤ 4 * X := (Nat.le_floor_iff (by linarith)).1 hn.2
    have h4 : (0 : ℝ) < n := by linarith
    refine ⟨h4, h3, ?_⟩
    rw [div_le_iff₀ h4]
    linarith
  have hterm : ∀ n ∈ Finset.Icc ⌊X⌋₊ ⌊4 * X⌋₊,
      y / n * min 1 (1 / (T * |Real.log (y / n)|)) ≤
        (if n = m ∨ n = m + 1 then 4 else 0) +
        (16 * X / T) * ((if n < m then 1 / ((m - n : ℕ) : ℝ) else 0) +
          (if m + 1 < n then 1 / ((n - (m + 1) : ℕ) : ℝ) else 0)) := by
    intro n hn
    obtain ⟨hn0, hn4, hyn⟩ := hnS n hn
    have hyn0 : 0 ≤ y / n := div_nonneg hy0.le hn0.le
    have hfar : ∀ d : ℝ, 0 < d → d ≤ |y - n| →
        y / n * min 1 (1 / (T * |Real.log (y / n)|)) ≤ (16 * X / T) * (1 / d) := by
      intro d hd hdle
      have h1 := pe_log_gap hy0 hn0 (by linarith : y ≤ 4 * X) hn4
      have h2 : d / (4 * X) ≤ |Real.log (y / n)| :=
        (div_le_div_of_nonneg_right hdle (by positivity)).trans h1
      have h3 : 1 / (T * |Real.log (y / n)|) ≤ 1 / (T * (d / (4 * X))) :=
        one_div_le_one_div_of_le (mul_pos hT (div_pos hd (by positivity)))
          (mul_le_mul_of_nonneg_left h2 hT.le)
      have h4 : (16 * X / T) * (1 / d) = 4 * (1 / (T * (d / (4 * X)))) := by
        field_simp
        ring
      rw [h4]
      exact mul_le_mul hyn ((min_le_right _ _).trans h3)
        (le_min zero_le_one (div_nonneg zero_le_one (mul_nonneg hT.le (abs_nonneg _))))
        (by norm_num)
    have hK : 0 ≤ 16 * X / T := div_nonneg (by positivity) hT.le
    by_cases hnear : n = m ∨ n = m + 1
    · rw [if_pos hnear]
      have h1 : y / n * min 1 (1 / (T * |Real.log (y / n)|)) ≤ 4 :=
        (mul_le_of_le_one_right hyn0 (min_le_left _ _)).trans hyn
      have h2 : 0 ≤ (16 * X / T) * ((if n < m then 1 / ((m - n : ℕ) : ℝ) else 0) +
          (if m + 1 < n then 1 / ((n - (m + 1) : ℕ) : ℝ) else 0)) := by
        refine mul_nonneg hK (add_nonneg ?_ ?_) <;> split_ifs <;>
          first
          | exact div_nonneg zero_le_one (Nat.cast_nonneg _)
          | exact le_rfl
      linarith
    rw [if_neg hnear, zero_add]
    rcases lt_or_gt_of_ne (fun h => hnear (Or.inl h)) with h | h
    · rw [if_pos h, if_neg (by omega : ¬ m + 1 < n), add_zero]
      refine hfar _ (by exact_mod_cast (by omega : 0 < m - n)) ?_
      rw [Nat.cast_sub h.le]
      have : (n : ℝ) ≤ y := le_trans (by exact_mod_cast h.le) hm1
      rw [abs_of_nonneg (by linarith : 0 ≤ y - n)]
      linarith
    · have h' : m + 1 < n := by omega
      rw [if_neg (by omega : ¬ n < m), if_pos h', zero_add]
      refine hfar _ (by exact_mod_cast (by omega : 0 < n - (m + 1))) ?_
      rw [Nat.cast_sub h'.le]
      push_cast
      have : (m : ℝ) + 1 ≤ n := by exact_mod_cast h'.le
      rw [abs_of_nonpos (by linarith : y - n ≤ 0)]
      linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hL : 0 ≤ Real.log (4 * X) := Real.log_nonneg (by linarith)
  have hnear : ∑ n ∈ Finset.Icc ⌊X⌋₊ ⌊4 * X⌋₊,
      (if n = m ∨ n = m + 1 then (4 : ℝ) else 0) ≤ 8 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have h1 : ((Finset.Icc ⌊X⌋₊ ⌊4 * X⌋₊).filter (fun n => n = m ∨ n = m + 1)).card ≤ 2 := by
      refine le_trans (Finset.card_le_card (fun n hn => ?_)) (Finset.card_le_two (a := m)
        (b := m + 1))
      rw [Finset.mem_filter] at hn
      simpa using hn.2
    have h2 : (((Finset.Icc ⌊X⌋₊ ⌊4 * X⌋₊).filter
        (fun n => n = m ∨ n = m + 1)).card : ℝ) ≤ 2 := by exact_mod_cast h1
    linarith
  have hlow : ∑ n ∈ Finset.Icc ⌊X⌋₊ ⌊4 * X⌋₊,
      (if n < m then 1 / ((m - n : ℕ) : ℝ) else 0) ≤ 1 + Real.log (4 * X) := by
    rw [← Finset.sum_filter]
    have hm0 : 0 < m := by
      have : (0 : ℝ) < m := by linarith
      exact_mod_cast this
    refine (pe_recip_sum _ m (fun n => m - n) (fun n hn => ?_) (fun a ha b hb hab => ?_)).trans
      (add_le_add le_rfl (Real.log_le_log (by exact_mod_cast hm0) (by linarith)))
    · rw [Finset.mem_filter] at hn
      have hlt : n < m := hn.2
      show m - n ∈ Finset.Icc 1 m
      rw [Finset.mem_Icc]
      omega
    · rw [Finset.coe_filter] at ha hb
      have h1 := ha.2
      have h2 := hb.2
      dsimp only at hab
      omega
  have hhigh : ∑ n ∈ Finset.Icc ⌊X⌋₊ ⌊4 * X⌋₊,
      (if m + 1 < n then 1 / ((n - (m + 1) : ℕ) : ℝ) else 0) ≤ 1 + Real.log (4 * X) := by
    rw [← Finset.sum_filter]
    have hN : 0 < ⌊4 * X⌋₊ := Nat.floor_pos.2 (by linarith)
    refine (pe_recip_sum _ ⌊4 * X⌋₊ (fun n => n - (m + 1)) (fun n hn => ?_)
      (fun a ha b hb hab => ?_)).trans
      (add_le_add le_rfl (Real.log_le_log (by exact_mod_cast hN) (Nat.floor_le (by linarith))))
    · rw [Finset.mem_filter, Finset.mem_Icc] at hn
      have hlt : m + 1 < n := hn.2
      have hle : n ≤ ⌊4 * X⌋₊ := hn.1.2
      show n - (m + 1) ∈ Finset.Icc 1 ⌊4 * X⌋₊
      rw [Finset.mem_Icc]
      omega
    · rw [Finset.coe_filter] at ha hb
      have h1 := ha.2
      have h2 := hb.2
      dsimp only at hab
      omega
  have h1 := mul_le_mul_of_nonneg_left (add_le_add hlow hhigh)
    (show (0 : ℝ) ≤ 16 * X / T from div_nonneg (by positivity) hT.le)
  have h2 : 16 * X / T * ((1 + Real.log (4 * X)) + (1 + Real.log (4 * X))) =
      32 * (X * (1 + Real.log (4 * X)) / T) := by ring
  linarith

theorem perron_error_bound : PerronErrorStatement := by
  obtain ⟨C₀, hC₀, hbound⟩ := Selberg.perron_kernel_bound
  refine ⟨64 * C₀ + 1, by linarith, ?_⟩
  intro X h x a hX hh hhX hx1 hx2 ha hx hxh
  have hX0 : 0 < X := by linarith
  have hx0 : 0 < x := by linarith
  have hh0 : 0 < h := by linarith
  have hxh0 : 0 < x + h := by linarith
  obtain ⟨S, hS⟩ : ∃ S : Finset ℕ, S = Finset.Icc ⌊X⌋₊ ⌊4 * X⌋₊ := ⟨_, rfl⟩
  have hn0 : ∀ n ∈ S, (0 : ℝ) < n := by
    intro n hn
    rw [hS, Finset.mem_Icc] at hn
    have h1 : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by norm_num; linarith)
    exact_mod_cast lt_of_lt_of_le one_pos (h1.trans hn.1)
  -- kernel error
  obtain ⟨e, he⟩ : ∃ e : ℝ → ℝ → ℂ,
      e = fun T y => perronJ T y - (if 1 < y then (1 : ℂ) else 0) := ⟨_, rfl⟩
  have herr : ∀ T : ℝ, 0 < T → ∀ y : ℝ, 0 < y → y ≠ 1 →
      ‖e T y‖ ≤ C₀ * (y * min 1 (1 / (T * |Real.log y|))) := by
    intro T hT y hy hy1
    have h1 := hbound y 1 T hy hy1 one_pos hT
    rw [he, ← mul_assoc]
    simpa [perronJ, Real.rpow_one] using h1
  have hne1 : ∀ z : ℝ, (∀ n : ℕ, z ≠ n) → ∀ n ∈ S, z / n ≠ 1 := by
    intro z hz n hn h1
    rw [div_eq_one_iff_eq (hn0 n hn).ne'] at h1
    exact hz n h1
  -- the short sum in terms of the indicators
  have hind : shortSum a h x = ∑ n ∈ S, a n *
      ((if 1 < (x + h) / n then (1 : ℂ) else 0) - (if 1 < x / n then (1 : ℂ) else 0)) := by
    have hlt : ∀ z : ℝ, 0 ≤ z → (∀ n : ℕ, z ≠ n) → ∀ n ∈ S, (1 < z / n ↔ n ≤ ⌊z⌋₊) := by
      intro z hz hzn n hn
      rw [one_lt_div (hn0 n hn), Nat.le_floor_iff hz]
      exact ⟨le_of_lt, fun h1 => lt_of_le_of_ne h1 (fun h2 => hzn n h2.symm)⟩
    have hsub : Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊ ⊆ S := by
      intro n hn
      rw [Finset.mem_Ioc] at hn
      rw [hS, Finset.mem_Icc]
      have h1 : ⌊X⌋₊ ≤ ⌊x⌋₊ := Nat.floor_le_floor hx1
      have h2 : ⌊x + h⌋₊ ≤ ⌊4 * X⌋₊ := Nat.floor_le_floor (by linarith)
      omega
    have h1 : ∀ n ∈ S, a n *
        ((if 1 < (x + h) / n then (1 : ℂ) else 0) - (if 1 < x / n then (1 : ℂ) else 0)) =
        if n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊ then a n else 0 := by
      intro n hn
      have hf : ⌊x⌋₊ ≤ ⌊x + h⌋₊ := Nat.floor_le_floor (by linarith)
      simp only [hlt (x + h) hxh0.le hxh n hn, hlt x hx0.le hx n hn, Finset.mem_Ioc]
      by_cases hA : n ≤ ⌊x⌋₊
      · rw [if_pos (hA.trans hf), if_pos hA, if_neg (by omega), sub_self, mul_zero]
      · by_cases hB : n ≤ ⌊x + h⌋₊
        · rw [if_pos hB, if_neg hA, if_pos ⟨by omega, hB⟩, sub_zero, mul_one]
        · rw [if_neg hB, if_neg hA, if_neg (by omega), sub_self, mul_zero]
    rw [Finset.sum_congr rfl h1, Finset.sum_ite_mem, Finset.inter_eq_right.2 hsub]
    rfl
  have hdiff : ∀ T : ℝ, perronIntegral a X h T x - shortAvg a h x =
      (h : ℂ)⁻¹ * ∑ n ∈ S, a n * (e T ((x + h) / n) - e T (x / n)) := by
    intro T
    rw [pe_perronIntegral a X h T x (by linarith) hx0 hxh0, ← hS, shortAvg, hind, ← mul_sub,
      ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [he]
    ring
  have hbd : ∀ T : ℝ, 0 < T → ‖perronIntegral a X h T x - shortAvg a h x‖ ≤
      h⁻¹ * (C₀ * ((∑ n ∈ S, (x + h) / n * min 1 (1 / (T * |Real.log ((x + h) / n)|))) +
        ∑ n ∈ S, x / n * min 1 (1 / (T * |Real.log (x / n)|)))) := by
    intro T hT
    rw [hdiff T, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hh0.le]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hh0.le)
    refine (norm_sum_le _ _).trans ?_
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun n hn => ?_
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (ha n)).trans ((norm_sub_le _ _).trans
      (add_le_add ?_ ?_))
    · exact herr T hT _ (div_pos hxh0 (hn0 n hn)) (hne1 _ hxh n hn)
    · exact herr T hT _ (div_pos hx0 (hn0 n hn)) (hne1 _ hx n hn)
  constructor
  · intro T hT
    have hT0 : 0 < T := by linarith
    refine (hbd T hT0).trans ?_
    have h1 := pe_E (y := x + h) hX (by linarith) (by linarith) hT0
    have h2 := pe_E (y := x) hX hx1 (by linarith) hT0
    rw [← hS] at h1 h2
    have hL : 0 ≤ Real.log (4 * X) := Real.log_nonneg (by linarith)
    obtain ⟨V, hV⟩ : ∃ V : ℝ, V = X * (1 + Real.log (4 * X)) / T := ⟨_, rfl⟩
    have hV0 : 0 ≤ V := hV ▸ div_nonneg (mul_nonneg hX0.le (by linarith)) hT0.le
    rw [← hV] at h1 h2 ⊢
    rw [div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hh0.le)
    refine (mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC₀).trans ?_
    nlinarith only [hV0, hC₀]
  · have hJ : ∀ y : ℝ, 0 < y → y ≠ 1 → Tendsto (fun T => e T y) atTop (𝓝 0) := by
      intro y hy hy1
      have hL : 0 < |Real.log y| := abs_pos.2 (Real.log_ne_zero_of_pos_of_ne_one hy hy1)
      refine squeeze_zero_norm' (a := fun T : ℝ => C₀ * (y * (1 / |Real.log y|)) * T⁻¹) ?_ ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
        refine (herr T hT y hy hy1).trans ?_
        have h1 : y * min 1 (1 / (T * |Real.log y|)) ≤ y * (1 / (T * |Real.log y|)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hy.le
        refine (mul_le_mul_of_nonneg_left h1 hC₀).trans (le_of_eq ?_)
        simp only [one_div, mul_inv]
        ring
      · have := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (C₀ * (y * (1 / |Real.log y|)))
        rwa [mul_zero] at this
    have h1 : Tendsto (fun T => (h : ℂ)⁻¹ *
        ∑ n ∈ S, a n * (e T ((x + h) / n) - e T (x / n))) atTop
        (𝓝 ((h : ℂ)⁻¹ * ∑ n ∈ S, a n * (0 - 0))) := by
      refine (tendsto_finset_sum S fun n hn => ?_).const_mul _
      exact ((hJ _ (div_pos hxh0 (hn0 n hn)) (hne1 _ hxh n hn)).sub
        (hJ _ (div_pos hx0 (hn0 n hn)) (hne1 _ hx n hn))).const_mul _
    simp only [sub_self, mul_zero, Finset.sum_const_zero] at h1
    have h2 := h1.add_const (shortAvg a h x)
    rw [zero_add] at h2
    refine h2.congr fun T => ?_
    rw [← hdiff T, sub_add_cancel]

end ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.ParsevalAux
