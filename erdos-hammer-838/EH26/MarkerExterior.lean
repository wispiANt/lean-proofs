module

public import EH26.MarkerPosteriors

/-! Enumerate the exterior lines before learning the marker under
test. The exterior pool may include extra candidates, for instance
all earlier observations on branches later lost to pruning. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Marker
open Erdos838.Geometry EH25.Geo

structure Exterior where
  faces : List Face
  ends : List (Point × Band)

namespace Exterior
variable (E : Exterior)

def pairLine (p q : Point) := if h : p.x < q.x then through p q h else vertical p

def vertices := E.faces.flatMap fun U => [U.a,U.b,U.c]

def lines :=
  (E.vertices.map vertical) ++ grid E.vertices E.vertices pairLine ++
  (E.ends.map fun t => endpoint t.1 t.2.lo) ++ (E.ends.map fun t => endpoint t.1 t.2.hi)

theorem length :
    E.lines.length = E.faces.length*3 + (E.faces.length*3)*(E.faces.length*3) + 2*E.ends.length := by
  have len (fs : List Face) : (fs.flatMap fun U => [U.a,U.b,U.c]).length = fs.length*3 := by
    induction fs with
    | nil => rfl
    | cons f fs ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons (a:=f),Nat.succ_mul]
      simp [Nat.add_comm]
  simp only [lines,List.length_append,List.length_map,grid_len,vertices,len]
  omega

variable {E} {p q : Point} {U V W : Face} {I : Band}

theorem vertex (u : U ∈ E.faces) (hp : corners U p) : p ∈ E.vertices := by
  exact List.mem_flatMap.mpr ⟨U,u,by simpa [corners] using hp⟩

def Safe (E : Exterior) (U : Face) := ∀ f ∈ E.lines, Miss U f

theorem Safe.vertical (h : E.Safe U) (v : V ∈ E.faces) (p) (hp : corners V p) :
    Miss U (Marker.vertical p) := by
  apply h
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_map.mpr ⟨p,vertex v hp,rfl⟩)))

theorem Safe.through (h : E.Safe U) (v : V ∈ E.faces) (w : W ∈ E.faces)
    (p q) (hp : corners V p) (hq : corners W q) (lt : p.x < q.x) :
    Miss U (Marker.through p q lt) := by
  apply h
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨p,vertex v hp,List.mem_map.mpr ⟨q,vertex w hq,dif_pos lt⟩⟩

theorem Safe.boundary (h : E.Safe U) (b : (p,I) ∈ E.ends) : ClearBand U p I := by
  constructor
  · apply h
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,b,rfl⟩))
  · apply h
    exact List.mem_append_right _ (List.mem_map.mpr ⟨_,b,rfl⟩)

theorem observed (r : Reading) (p : Point) (h : r.obs.see p = some U)
    (miss : ¬∃ f ∈ E.lines, Cutting.touches (r.obs.see p) f) : E.Safe U := by
  rw [h] at miss
  exact fun f hf t => miss ⟨f,hf,t⟩

end Exterior

end EH26.Geo.Words.Game.Marker
