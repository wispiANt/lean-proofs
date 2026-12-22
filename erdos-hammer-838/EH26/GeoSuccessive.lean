module

public import EH26.GeoRealMin

/-! The all-triples convention agrees exactly with testing successive slopes.
Singletons and pairs are accepted in either direction. -/

@[expose] public section
namespace EH26.Geo
open Erdos838.Geometry Erdos838.Extraction.Plane EH25.Geo.Cutting

def Adjacent {α : Type} (P : α → α → α → Prop) : List α → Prop
  | a::b::c::l => P a b c ∧ Adjacent P (b::c::l)
  | _ => True

def Successive (xs : List Point) (d : Dir) :=
  Adjacent (fun a b c => Turns d (slope a b) (slope b c)) xs

private theorem trans {d : Dir} {x y z : Rat} (a : Turns d x y) (b : Turns d y z) :
    Turns d x z := by
  cases d <;> unfold Turns at * <;> grind

private theorem between {d : Dir} {a b c : Point} (ab : a.x < b.x) (bc : b.x < c.x)
    (t : Turns d (slope a b) (slope b c)) :
    Turns d (slope a b) (slope a c) ∧ Turns d (slope a c) (slope b c) := by
  cases d
  · exact chord ab bc t
  · exact (chord_rev ab bc t).symm

private theorem prepend {d : Dir} {a b c : Point} {l : List Point}
    (o : Ordered (a::b::c::l)) (t : Turns d (slope a b) (slope b c))
    (h : Homogeneous (b::c::l) d) : Homogeneous (a::b::c::l) d := by
  obtain ⟨first,rest⟩ := List.pairwise_cons.mp o
  obtain ⟨second,tail⟩ := List.pairwise_cons.mp rest
  have ab := first b List.mem_cons_self
  have bc := second c List.mem_cons_self
  have new (p : Point) (hp : p ∈ c::l) : Turns d (slope a b) (slope b p) := by
    rcases List.mem_cons.mp hp with rfl|u
    · exact t
    have cp := (List.pairwise_cons.mp tail).1 p u
    have w := h b (by simp) c (by simp) p (by simp [u]) bc cp
    exact trans t (between bc cp w).1
  intro x hx y hy z hz xy yz
  have ax : a.x ≤ x.x := by
    rcases List.mem_cons.mp hx with rfl|u
    · exact Rat.le_refl
    · exact Rat.le_of_lt (first x u)
  have hy' := (List.mem_cons.mp hy).resolve_left (by grind)
  have hz' := (List.mem_cons.mp hz).resolve_left (by grind)
  rcases List.mem_cons.mp hx with rfl|hx
  · rcases List.mem_cons.mp hy' with rfl|hy'
    · exact new z ((List.mem_cons.mp hz').resolve_left (by grind))
    have by' := second y hy'
    have w := h b List.mem_cons_self y (List.mem_cons_of_mem _ hy') z hz' by' yz
    exact trans (between ab by' (new y hy')).2 w
  · exact h x hx y hy' z hz' xy yz

theorem successive {xs : List Point} (o : Ordered xs) (d : Dir) :
    Successive xs d ↔ Homogeneous xs d := by
  induction xs with
  | nil => simp [Successive,Adjacent,Homogeneous]
  | cons a l ih =>
    match l with
    | [] => simp [Successive,Adjacent,Homogeneous]
    | [b] =>
      refine ⟨?_,fun _ => True.intro⟩
      intro _ x hx y hy z hz xy yz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy hz
      grind
    | b::c::l =>
      have tail := (List.pairwise_cons.mp o).2
      specialize ih tail
      constructor
      · rintro ⟨turn,rest⟩
        exact prepend o turn (ih.mp rest)
      · intro h
        exact ⟨h a (by simp) b (by simp) c (by simp) ((List.pairwise_cons.mp o).1 _ (by simp))
          ((List.pairwise_cons.mp tail).1 _ (by simp)),ih.mpr (hom_sub h (by simp))⟩

end EH26.Geo
