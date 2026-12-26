import ErdosDiscrepancy.Specs.Statements
import ErdosDiscrepancy.Impl.FourierReduction.CMFSpace

open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Impl.FourierReduction

theorem verify_m01c_cmf_space :
    CompactSpace CMF ∧ T2Space CMF ∧ SecondCountableTopology CMF ∧
      (∀ n : ℕ, Continuous (cmfEval n)) ∧
      (∀ n : ℕ, Measurable (cmfEval n)) ∧
      (∀ n : ℕ, Continuous (cmfSumSq n)) ∧
      (∀ n : ℕ, Measurable (cmfSumSq n)) ∧
      (∀ n : ℕ, ∀ g : CMF, 0 ≤ cmfSumSq n g) ∧
      (∀ (g : ℕ → ℂ) (hg : IsCompletelyMultiplicative g)
        (hunit : ∀ n : ℕ, 1 ≤ n → ‖g n‖ = 1),
        ∀ n : ℕ, 1 ≤ n → (cmfMk g hg hunit).1 n = g n) :=
  ⟨inferInstance, inferInstance, inferInstance,
    continuous_cmfEval, measurable_cmfEval,
    continuous_cmfSumSq, measurable_cmfSumSq, cmfSumSq_nonneg,
    fun g hg hunit n hn => cmfMk_apply g hg hunit hn⟩
