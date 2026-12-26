import Mathlib
import ErdosDiscrepancy.Impl.FourierReduction.Complexification

open ErdosDiscrepancy.Impl.FourierReduction

universe u

theorem verify_m01e_complexification
    (𝕜 : Type) [RCLike 𝕜] (H : Type u)
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] :
    ∃ (Hc : Type u) (_ : NormedAddCommGroup Hc) (_ : InnerProductSpace ℂ Hc)
      (_ : CompleteSpace Hc) (ι : H → Hc),
      (∀ x y : H, ι (x + y) = ι x + ι y) ∧ (∀ x : H, ‖ι x‖ = ‖x‖) :=
  exists_complexification 𝕜 H
