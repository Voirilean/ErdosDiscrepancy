import ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux.VKZeroFreeAux.ExpSumLargeLambdaAux.VKIntegralAux.Lemma32Aux.DiscreteFourier

open scoped BigOperators
open ErdosDiscrepancy.Impl.LogAveragedElliott.ShortSumsAux.HighFreqAux

theorem verify_vkExp_add (N : Nat) (a b : Int) : VKExp N (a + b) = VKExp N a * VKExp N b :=
  vkExp_add N a b

theorem verify_vkExp_norm (N : Nat) (m : Int) : Complex.abs (VKExp N m) = 1 := vkExp_norm N m

theorem verify_vkExp_eq_one_iff (N : Nat) (m : Int) (hN : 0 < N) (hm : Int.natAbs m < N) :
    VKExp N m = 1 <-> m = 0 := vkExp_eq_one_iff N m hN hm

theorem verify_vkExp_orthogonality_zero (N : Nat) (hN : 0 < N) :
    (∑ tau ∈ Finset.range N, VKExp N ((tau : Int) * 0)) = (N : Complex) :=
  vkExp_orthogonality_zero N hN

theorem verify_vkExp_orthogonality (N : Nat) (hN : 0 < N) (m : Int) (hm : m != 0)
    (hmN : Int.natAbs m < N) : (∑ tau ∈ Finset.range N, VKExp N ((tau : Int) * m)) = 0 :=
  vkExp_orthogonality N hN m hm hmN

theorem verify_vk_parseval (N B : Nat) (hB : 2 * B < N) (f : Int -> Complex)
    (hf : forall m, f m != 0 -> Int.natAbs m <= B) :
    (∑ tau ∈ Finset.range N,
        Complex.abs (∑ m ∈ Finset.Icc (-(B : Int)) B, f m * VKExp N ((tau : Int) * m)) ^ 2
      = (N : Complex) * ∑ m ∈ Finset.Icc (-(B : Int)) B, Complex.abs (f m) ^ 2) :=
  vk_parseval N B hB f hf

theorem verify_vk_indicator (N B : Nat) (hB : 2 * B < N) (m : Int) (hm : Int.natAbs m <= B) :
    ((N : Complex)⁻¹ * ∑ tau ∈ Finset.range N, VKExp N ((tau : Int) * m)) =
      if m = 0 then 1 else 0 :=
  vk_indicator N B hB m hm

theorem verify_vk_amgm_real (s : Nat) (a : Fin s -> Real) (hs : 0 < s)
    (ha : forall i, 0 <= a i) : (∏ i, a i) <= (∑ i, (a i) ^ (s : Nat)) / (s : Real) :=
  vk_amgm_real s a hs ha

theorem verify_vk_amgm_complex (s : Nat) (z : Fin s -> Complex) (hs : 0 < s) :
    (∏ i, Complex.abs (z i) ^ 2) <= (∑ i, Complex.abs (z i) ^ (2 * s)) / (s : Real) :=
  vk_amgm_complex s z hs
