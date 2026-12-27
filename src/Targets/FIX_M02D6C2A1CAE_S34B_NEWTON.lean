import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.VKIntegralAux.Lemma32Aux.NewtonFibre

open scoped BigOperators
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

/-- Ford Lemma 3.2, step 3, item (3): `|B_d(v)| <= d!` for `d < p`. -/
theorem verify_newton_fibre_d (d p : Nat) [NeZero p] (hp : p.Prime) (hd : d < p)
    (v : Fin d -> ZMod p) : (VKFibre d d v).card <= Nat.factorial d :=
  vkFibre_card_d d p hp hd v

/-- Ford Lemma 3.2, step 3, item (2): `|B_s(w)| <= d! * p ^ (s - d)`. -/
theorem verify_newton_fibre_s (s d p : Nat) [NeZero p] (hp : p.Prime) (hd : d < p)
    (hsd : d <= s) (w : Fin d -> ZMod p) :
    (VKFibre s d w).card <= Nat.factorial d * p ^ (s - d) :=
  vkFibre_card s d p hp hd hsd w
