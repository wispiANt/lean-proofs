module

public import EH25.GeoBands
public import EH26.MarkerRegistered

/-! Terminal data for rational observations. Group intervals have
strictly disjoint closures in increasing slope rank. Endpoints avoid
an arbitrary finite list, even for empty groups. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Marker
open RealPlane Erdos838.Geometry EH25.Geo.Separation

structure Terminal (g : Nat) where
  point : Point
  band : Nat → Band
  gap : ∀ i, (band i).lo < (band i).hi
  order : ∀ i j, i < j → j < g → (band i).hi < (band j).lo

namespace Terminal
variable {g : Nat} {D : Type}

private theorem matched {bad : List Rat} {xss : List (List Rat)} {is : List Band}
    (h : Match bad xss is) :
    xss.length = is.length ∧ ∀ i, ∀ hx : i < xss.length, ∀ hi : i < is.length,
      Fits bad xss[i] is[i] := by
  induction h with
  | nil => exact ⟨rfl,fun _ hx => False.elim (by simp at hx)⟩
  | cons here _ ih =>
    refine ⟨by simp [ih.1],?_⟩
    intro i hx hi
    cases i with
    | zero => exact here
    | succ i => exact ih.2 i (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ hi)

theorem place (p : Point) (groups : Nat → List Rat) (bad : List Rat)
    (ord : ∀ i j, i < j → j < g → Earlier (groups i) (groups j)) :
    ∃ Y : Terminal g, Y.point = p ∧ ∀ i < g, Fits bad (groups i) (Y.band i) := by
  let blocks := (List.range g).map groups
  have len : blocks.length = g := by simp [blocks]
  have strict : blocks.Pairwise Earlier := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt
    unfold blocks
    rw [List.getElem_map,List.getElem_map,List.getElem_range,List.getElem_range]
    exact ord i j lt (by omega)
  obtain ⟨is,ok,pair⟩ := intervals blocks bad strict
  obtain ⟨length,fits⟩ := matched ok
  let I : Nat → Band := fun i => is.getD i ⟨0,1⟩
  have e (i : Nat) (hi : i < is.length) : I i = is[i] := by
    rw [show I i = is.getD i ⟨0,1⟩ from rfl,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    rfl
  have good (i : Nat) (hi : i < g) : Fits bad (groups i) (I i) := by
    have hi' : i < is.length := by omega
    have t := fits i (by omega) hi'
    unfold blocks at t
    rw [List.getElem_map,List.getElem_range] at t
    rwa [e i hi']
  refine ⟨⟨p,I,?_,?_⟩,rfl,good⟩
  · intro i
    by_cases hi : i < g
    · exact (good i hi).1
    · have no : is.length ≤ i := by omega
      rw [show I i = is.getD i ⟨0,1⟩ from rfl,List.getD_eq_getElem?_getD,List.getElem?_eq_none no]
      decide
  · intro i j lt hj
    have hi : i < is.length := by omega
    have hj' : j < is.length := by omega
    rw [e i hi,e j hj']
    exact List.pairwise_iff_getElem.mp pair i j hi hj' lt

end Terminal
end EH26.Geo.Words.Game.Marker
