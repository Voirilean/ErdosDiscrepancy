import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Impl.LogAveragedElliott.CMReduction.LogMass

open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Impl.LogAveragedElliott.CMReduction.LogMass

theorem verify_m02b4_log_mass :
    (∀ (y z : ℝ), 1 ≤ z → z ≤ y →
        ∑ n ∈ Finset.Ioc ⌊z⌋₊ ⌊y⌋₊, (1 : ℝ) / (n : ℝ) ≤ Real.log (y / z) + 2) ∧
    (∀ (a d : ℕ), 1 ≤ a → 1 ≤ d → ∀ b : ℤ,
        ((Finset.range d).filter (fun (r : ℕ) => (d : ℤ) ∣ (a : ℤ) * (r : ℤ) + b)).card ≤ a) ∧
    (∀ (a d : ℕ), 1 ≤ a → 1 ≤ d → ∀ b : ℤ, 2 * |b| < d →
        ∀ x ω : ℝ, 1 ≤ x / ω → ω ≤ x → 2 * |b| ≤ x → 1 ≤ ω →
          ∑ n ∈ Finset.Ioc ⌊x / ω⌋₊ ⌊x⌋₊,
              (if 0 < (a : ℤ) * (n : ℤ) + b ∧ (d : ℤ) ∣ (a : ℤ) * (n : ℤ) + b
               then (1 : ℝ) / (n : ℝ) else 0) ≤
            (2 * (a : ℝ) / (d : ℝ)) * (Real.log ω + 5)) ∧
    (∀ (g : ℕ → ℂ), (∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ 1) →
        ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (t X Y : ℝ), 1 ≤ Y → Y ≤ X →
          pretentiousDist g χ t X ≤ pretentiousDist g χ t Y + 2 * (Real.log (X / Y) + 1)) :=
  ⟨fun y z hz hzy => harmonic_range y z hz hzy, fun a d ha hd b => class_count a d ha hd b,
    fun a d ha hd b hbd x ω h1 h2 hx hω => ap_mass a d ha hd b hbd x ω h1 h2 hx hω,
    fun g hg q χ t X Y hY hYX => pretentious_shift g hg q χ t X Y hY hYX⟩
