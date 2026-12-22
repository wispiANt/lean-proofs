module

public import EH26.Front

@[expose] public section
namespace EH26.Splice
open Erdos838.Geometry EH26.Geo

def ClosePairs (X Y : Ranks) (s : Nat) (ys : List Point) :=
  ∀ u ∈ ys, ∀ v ∈ ys, u.x < v.x →
    X v (slope u v) < X u (slope u v) + s ∧
    Y v (-slope u v) < Y u (-slope u v) + s

theorem crossing {X Y : Ranks} {s q D : Nat} (mx : Mono X) (my : Mono Y)
    (bx : Bounded X D) (by' : Bounded Y D) (hs : 0 < s) (hq : D < q*s)
    {u v : Point} (ag : profile X (flipRank Y) s q u = profile X (flipRank Y) s q v)
    {t : Rat} (gain : Y u (-t) < Y v (-t)) : X v t < X u t + s := by
  have m : Mono (flipRank (flipRank Y)) := by
    intro p a b h
    unfold flipRank
    exact my p _ _ (by grind)
  exact limit_gap mx m bx (fun p t => by' p (-t)) hs hq ag gain

theorem common {X Y : Ranks} {s q D : Nat} (mx : Mono X) (my : Mono Y)
    (bx : Bounded X D) (by' : Bounded Y D) (hs : 0 < s) (hq : D < q*s)
    (xs : List Point) (hp : 0 < xs.length)
    (g : ∀ u ∈ xs, ∀ v ∈ xs, u.x < v.x →
      X u (slope u v) < X v (slope u v) ∧ Y u (-slope u v) < Y v (-slope u v)) :
    ∃ ys, ys.Sublist xs ∧ xs.length ≤ ((D+1)^q*(D+1)^q)*ys.length ∧ ClosePairs X Y s ys := by
  let F := fun p => (profile X (flipRank Y) s q p, profile Y (flipRank X) s q p)
  let L := words (D+1) q
  have covered (p) (_ : p ∈ xs) : F p ∈ pairs Prod.mk L L :=
    mem_pairs _ (prof_mem (X:=X) (Y:=flipRank Y) (fun p t => by' p (-t)) s q p)
      (prof_mem (X:=Y) (Y:=flipRank X) (fun p t => bx p (-t)) s q p)
  obtain ⟨c,_,h⟩ := frequent xs F _ covered hp
  rw [length_pairs,show L.length = (D+1)^q from word_count ..] at h
  refine ⟨_,List.filter_sublist,h,?_⟩
  intro u hu v hv uv
  obtain ⟨a,b⟩ := List.mem_filter.mp hu
  obtain ⟨d,e⟩ := List.mem_filter.mp hv
  have eq : F u = F v := (eq_of_beq b).trans (eq_of_beq e).symm
  obtain ⟨x,y⟩ := g _ a _ d uv
  exact ⟨crossing mx my bx by' hs hq (congrArg Prod.fst eq) y,
    crossing my mx by' bx hs hq (congrArg Prod.snd eq)
      (by rw [show - -slope u v = slope u v by grind]; exact x)⟩
