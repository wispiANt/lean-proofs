module

public import Joined.LargeK.Prefix
public import Joined.Window.Basic

@[expose] public section

open Finset

namespace WindowRanks
open Window

/-- LR 2.1 in Window notation. The transfer is adapted from earlier work on this problem. -/
theorem prefix_witness (a : Parameters) (D : Family a.n)
    (hShift : Shifted D) (hAdm : Admissible a D)
    (X : Fin a.r → Row a.n) (hX : ∀ i, X i ∈ D) :
    ∃ y ≤ a.n, a.t + ∑ i, prefixCount y (X i) ≤ y := by
  have hRight : LargeK.Right D := by
    intro A hA x hx y hxy hy
    exact hShift A x y hA hx hy hxy
  have hUnion : LargeK.UnionBound (a.n - a.t) (fun _ : Fin a.r => D) := by
    intro Y hY
    have ht := hAdm.2 Y hY
    have hcompl : (univ.filter fun x => ∀ i, x ∉ Y i) = (univ.biUnion Y)ᶜ := by
      ext x
      simp
    rw [hcompl, card_compl, Fintype.card_fin] at ht
    have hcard : (univ.biUnion Y).card ≤ a.n := by
      simpa using card_le_univ (univ.biUnion Y)
    omega
  obtain ⟨h, _, hcost⟩ := LargeK.prefix_of_right (fun _ => hRight) hUnion X hX
  have heq (i : Fin a.r) :
      X i \ LargeK.suffix a.n h = (X i) ∩ initialSegment a.n (a.n - h) := by
    ext j
    simp only [mem_sdiff, mem_inter, LargeK.mem_suffix, mem_initialSegment]
    constructor <;> rintro ⟨hj, hp⟩ <;> exact ⟨hj, by omega⟩
  simp only [heq] at hcost
  have ht : a.t ≤ a.n := by
    have hin := hAdm.2 X hX
    have hc := card_le_univ (univ.filter fun x => ∀ i, x ∉ X i)
    rw [Fintype.card_fin] at hc
    exact hin.trans hc
  exact ⟨a.n - h, Nat.sub_le _ _, by unfold prefixCount; omega⟩

end WindowRanks
