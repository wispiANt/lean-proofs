module

public import Joined.LargeK.Prefix
public import Joined.Window.Basic

@[expose] public section

open Finset
open scoped BigOperators

namespace Window.Location

theorem prefix_witness (a : Window.Parameters) (D : Window.Family a.n)
    (hShift : Window.Shifted D) (hAdm : Window.Admissible a D)
    (X : Fin a.r → Window.Row a.n) (hX : ∀ i, X i ∈ D) :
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
  obtain ⟨h, hh, hcost⟩ := LargeK.prefix_of_right (fun _ => hRight) hUnion X hX
  have heq (i : Fin a.r) :
      X i \ LargeK.suffix a.n h = (X i).filter (fun j => j.val < a.n - h) := by
    ext j
    simp only [mem_sdiff, mem_filter, LargeK.mem_suffix]
    constructor <;> rintro ⟨hj, hp⟩ <;> exact ⟨hj, by omega⟩
  simp only [heq] at hcost
  have ht : a.t ≤ a.n := by
    have hin := hAdm.2 X hX
    have hc := card_le_univ (univ.filter fun x => ∀ i, x ∉ X i)
    rw [Fintype.card_fin] at hc
    exact hin.trans hc
  have hEq (i : Fin a.r) :
      ((X i).filter (fun j => j.val < a.n-h)).card = prefixCount (a.n-h) (X i) := by
    unfold prefixCount
    congr 1
    ext j
    simp [mem_initialSegment]
  simp_rw [hEq] at hcost
  exact ⟨a.n-h, Nat.sub_le _ _, by omega⟩

end Window.Location
