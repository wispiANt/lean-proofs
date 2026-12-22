module

public import EH26.AltPrefix

/-!
Two finite inequalities for the predecessor-code optimization.
The user-facing statements use increasing horizontal order.
-/

@[expose] public section
namespace EH26.Alt
open Erdos838.Geometry Erdos838.Core EH25.Geo.Cutting

theorem Complete.reverse {xs : List Point} {d : Dir} {cs : Chains}
    (h : Complete xs d cs) : Complete xs.reverse d (cs.map List.reverse) := by
  have rev (c : List Point) : Homogeneous c.reverse d ↔ Homogeneous c d := by
    simp [Homogeneous]
  constructor
  · have nd := h.nd
    clear h
    induction cs with
    | nil => simp
    | cons c cs ih =>
      obtain ⟨no,nd⟩ := List.nodup_cons.mp nd
      rw [List.map_cons,List.nodup_cons]
      refine ⟨?_,ih nd⟩
      intro e
      obtain ⟨y,hy,r⟩ := List.mem_map.mp e
      have yc : y = c := by simpa only [List.reverse_reverse] using congrArg List.reverse r
      exact no (yc ▸ hy)
  · intro c
    constructor
    · intro mem
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp mem
      obtain ⟨s,ne,hom⟩ := (h.mem _).mp hu
      exact ⟨s.reverse,by simpa using ne,(rev _).mpr hom⟩
    · rintro ⟨s,ne,hom⟩
      exact List.mem_map.mpr ⟨c.reverse,(h.mem _).mpr
        ⟨by simpa using s.reverse,by simpa using ne,(rev _).mpr hom⟩, List.reverse_reverse c⟩

def First (v : Point) (c : List Point) := ∃ tail, c = v :: tail

end EH26.Alt
