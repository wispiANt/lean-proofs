module

public import EH26.DenseExpose

/-! All possible lines from the other branches, prior to *any*
pruning decisions. The bound is polynomial in the number of slots
and leaves and independent of the number of ordinary histories. -/

@[expose] public section
noncomputable section
namespace EH26.Dense.Album
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry Registers Registers.Process
open Laws Laws.Source Geo.Words.Game.Marker EH25.Geo
open EH25.Opt (cap)
variable {X P : Type} {k d N G : Nat} {s : Laws.Source X k d}
    (A : Album s N P) (G : Nat) (ts : List (Test (Grid X)))
    (T : Law (Grid X)) (x : Grid X)

def others := (T.atoms.map Prod.fst).filter fun y => !(Process.agrees ts x y)

def exterior : Exterior where
  faces := EH25.Geo.grid (others ts T x) (List.range N) fun y j =>
    let v := s.label y.1.1
    (A.seen j y.1.1).getD ⟨v,v,v⟩
  ends := (others ts T x).map fun y =>
    let R := terminal s.F G (s.label y.1.1)
    (R.point,R.band (Param.group s.F.q G y.2))

def price (k N : Nat) :=
  cap k*N*3 + (cap k*N*3)*(cap k*N*3) + 2*cap k

theorem limit (h : T.atoms.length ≤ cap k) :
    (A.exterior G ts T x).lines.length ≤ price k N := by
  have u : (others ts T x).length ≤ cap k := by
    apply Nat.le_trans (List.length_filter_le ..)
    rw [List.length_map]
    exact h
  rw [Exterior.length]
  simp only [exterior,grid_len,List.length_map,List.length_range,price]
  have e := Nat.mul_le_mul_right 3 (Nat.mul_le_mul_right N u)
  exact Nat.add_le_add (Nat.add_le_add e (Nat.mul_le_mul e e)) (Nat.mul_le_mul_left 2 u)

theorem other (y : Grid X) : y ∈ others ts T x ↔ Occurs T y ∧ Process.agrees ts x y ≠ true := by
  rw [others,List.mem_filter]
  simp only [List.mem_map,Bool.not_eq_true',Bool.not_eq_true]
  constructor
  · rintro ⟨⟨⟨z,r⟩,h,rfl⟩,e⟩
    exact ⟨⟨r,h⟩,e⟩
  · rintro ⟨⟨r,h⟩,e⟩
    exact ⟨⟨_,h,rfl⟩,e⟩

variable {ts T x}
theorem exterior_mem {M : Law (Grid X)}
    (h : ∀ y, Process.agrees ts x y ≠ true → (Occurs T y ↔ Occurs M y))
    (f : Cutting.Line) :
    f ∈ (A.exterior G ts T x).lines ↔ f ∈ (A.exterior G ts M x).lines := by
  have eq (y) : y ∈ others ts T x ↔ y ∈ others ts M x := by
    rw [other,other]
    exact ⟨fun ⟨a,b⟩ => ⟨(h _ b).mp a,b⟩,fun ⟨a,b⟩ => ⟨(h _ b).mpr a,b⟩⟩
  simp only [Exterior.lines,Exterior.vertices,exterior,EH25.Geo.grid,List.mem_append,
    List.mem_map,List.mem_flatMap,eq]

end EH26.Dense.Album
