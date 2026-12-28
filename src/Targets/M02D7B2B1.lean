import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare.MeanValue.UnitIntervalSampling

noncomputable section

open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqMeanSquare

theorem verify_m02d7b2b1 (f g : ℝ → ℝ) (R : ℝ) (S : Finset ℝ)
    (hf : Continuous f) (hg : Continuous g)
    (hn : ∀ x, 0 ≤ f x) (hgn : ∀ x, 0 ≤ g x)
    (hd : ∀ x, ∃ d : ℝ, HasDerivAt f d x ∧ |d| ≤ g x)
    (hR : 0 ≤ R)
    (hS : ∀ t ∈ S, -R ≤ t ∧ t + 1 ≤ R)
    (hsep : ∀ t ∈ S, ∀ r ∈ S, t ≠ r → 1 ≤ |t - r|) :
    ∑ t ∈ S, f t ≤ ∫ x in (-R)..R, f x + g x :=
  unit_interval_sampling f g R S hf hg hn hgn hd hR hS hsep
