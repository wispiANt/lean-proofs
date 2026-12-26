module

public import ChanPak.GadgetCounts
public import ChanPak.GadgetRealize

@[expose] public section


/-! Turning a comparison of quotients of ratios into a single CRLE instance. -/
open Order
open scoped Classical
namespace ChanPak
open Gadget

theorem ratio_pair (H J : Marked) :
    ratio (pair H J) = size H + (1 + ratio J / ratio H)⁻¹ := by
  have h1 : (0 : ℚ) < count H := Nat.cast_pos.mpr (linearExtensionCount_pos H.carrier)
  have h2 : (0 : ℚ) < count J := Nat.cast_pos.mpr (linearExtensionCount_pos J.carrier)
  have h3 : (0 : ℚ) < deleted H := Nat.cast_pos.mpr (linearExtensionCount_pos (Rest H))
  have h4 : (0 : ℚ) < deleted J := Nat.cast_pos.mpr (linearExtensionCount_pos (Rest J))
  unfold ratio
  rw [count_pair, deleted_pair]
  push_cast
  rw [div_div_div_comm]
  field_simp
  ring

theorem compare_ratios (H J K L : Marked) :
    ∃ A B : Marked, size A ≤ max (size H) (size K) + size J + 1 ∧
      size B ≤ max (size H) (size K) + size L + 1 ∧
      (CRLE A B ↔ ratio J / ratio H = ratio L / ratio K) := by
  obtain ⟨U,hu,cu,du⟩ := padding H _ (le_max_left _ (size K))
  obtain ⟨V,hv,cv,dv⟩ := padding K _ (le_max_right (size H) _)
  refine ⟨pair U J, pair V L, by rw [size_pair,hu], by rw [size_pair,hv], ?_⟩
  have hu' : ratio U = ratio H := by rw [ratio,cu,du,ratio]
  have hv' : ratio V = ratio K := by rw [ratio,cv,dv,ratio]
  rw [crle_iff_ratio, ratio_pair, ratio_pair, hu, hv, hu', hv',
    add_right_inj, inv_inj, add_right_inj]

end ChanPak
