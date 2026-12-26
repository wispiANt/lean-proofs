module

public import ChanPak.FibersSplit
public import PaperLib.Combinatorics.LatticePolytope.IntegralEquiv
public import Mathlib.Tactic.Ring

@[expose] public section


/-!
The two product pieces contribute the two extension-count products. This proof
uses Stanley's order-polytope formula as formalized by PaperLib.
-/
open Set MeasureTheory
open scoped Classical
noncomputable section
namespace ChanPak

theorem Fibers.block_unit (I : Type) [PartialOrder I] [Fintype I] :
    volume.real (Fibers.block I 1) =
      (Order.linearExtensionCount I : ℝ) / (Fintype.card I).factorial := by
  apply (eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))).mpr
  rw [mul_comm]
  exact PaperLib.LatticePolytope.factorial_mul_volume_orderPolytope I

open Fibers in
theorem fiberVolume (P Q : Marked) (m : ℕ) (_hm : 2 ≤ m) (hp : size P = m)
    (hq : size Q = m) : FiberVolume P Q m := by
  intro p q d hp' hq' hd
  rw [region_real P Q p q d hp'.le hq'.le, slab_real _ _ hp' hq' hd, slab_real _ _ hp' hq' hd,
      block_unit, block_unit, block_unit, block_unit, Order.linearExtensionCount_orderDual,
      Order.linearExtensionCount_orderDual, Fintype.card_orderDual, Fintype.card_orderDual,
      rest_card, rest_card, hp, hq, show Fintype.card P.carrier = m from hp,
      show Fintype.card Q.carrier = m from hq]
  unfold volForm aa bb count deleted
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end ChanPak
