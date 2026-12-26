module

public import ChanPak.ComparatorPair
public import ChanPak.ComparatorWord

@[expose] public section


open Computability
open scoped Classical
namespace ChanPak
open Comparator Gadget
variable {α Γ : Type} [Finite Γ] {ea : α → List Γ} {H J K L : α → Marked}

/-- Pad the two denominator posets to the same size, then equalize the comparator sizes. -/
theorem fast_compare (hH : FastMarked ea H) (hJ : FastMarked ea J)
    (hK : FastMarked ea K) (hL : FastMarked ea L) :
    ∃ A B : α → Marked, FastMarked ea A ∧ FastMarked ea B ∧
      ∀ x, 2 ≤ size (A x) ∧ size (A x) = size (B x) ∧
        (CRLE (A x) (B x) ↔ ratio (J x) / ratio (H x) = ratio (L x) / ratio (K x)) := by
  obtain ⟨U,hU,hu⟩ := fast_pad hH hK.size
  obtain ⟨V,hV,hv⟩ := fast_pad hK hH.size
  have hX := fast_pair hU hJ
  have hY := fast_pair hV hL
  obtain ⟨A,hA,ha⟩ := fast_pad hX hY.size
  obtain ⟨B,hB,hb⟩ := fast_pad hY hX.size
  refine ⟨A,B,hA,hB,fun x => ⟨?_,?_,?_⟩⟩
  · rw [(ha x).1]
    exact Nat.add_le_add (size_pos _) (size_pos _)
  · rw [(ha x).1,(hb x).1,add_comm]
  · rw [crle_iff_ratio,(ha x).2,(hb x).2,ratio_pair,ratio_pair,
      (hu x).1,(hv x).1,(hu x).2,(hv x).2, Nat.add_comm (size (K x)),
      add_right_inj,inv_inj,add_right_inj]

end ChanPak
