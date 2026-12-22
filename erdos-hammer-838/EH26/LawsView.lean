module

public import EH26.LawsModel

/-! Only the selected chains and cells are exposed, even though the
population carries a draw for every instant. -/

@[expose] public section
namespace EH26.Laws.Source
open Erdos838.Core Erdos838.Extraction EH25.Geo Registers
variable {X : Type} {k d : Nat} (s : Source X k d) (w : s.Sample)

def one (j : Nat) := fun i => decide (i = j)
def none (_ : Nat) := false
def reveal (r : Bool) (i : Nat) (x : X) := if r then s.reg i x else 0
def entry (r : Bool) (x : X) := if r then s.first x else 0

def event (p : Nat → Bool) (i : Nat) : Event (Path X) where
  base := code w.xs fun x => (s.hist i x.1, x.2 i)
  cell x := s.cell i x.1
  past := code w.xs fun x => (s.prev i p).map fun j => (s.cell j x.1,x.2 j)
  register x := s.reg i x.1

def key (r : Bool) (p : Nat → Bool) (i : Nat) :=
  code w.xs fun x => ((s.event w p i).before x, s.reveal r i x.1)

def Same (i : Nat) (x y : Path X) :=
  s.hist i x.1 = s.hist i y.1 ∧ x.2 i = y.2 i

def Seen (p : Nat → Bool) (i : Nat) (x y : Path X) :=
  ∀ j ∈ s.prev i p, s.cell j x.1 = s.cell j y.1 ∧ x.2 j = y.2 j

theorem base_eq {x y : Path X} (hx : x ∈ w.xs) (hy : y ∈ w.xs) (p) (i) :
    (s.event w p i).base x = (s.event w p i).base y ↔ s.Same i x y := by
  simp only [event,code_eq _ _ hx hy,Prod.mk.injEq,Same]

theorem before_eq {x y : Path X} (hx : x ∈ w.xs) (hy : y ∈ w.xs) (p) (i) :
    (s.event w p i).before x = (s.event w p i).before y ↔ s.Same i x y ∧ s.Seen p i x y := by
  simp only [Exposure.before,pair,Prod.mk.injEq,s.base_eq w hx hy]
  simp only [event,code_eq _ _ hx hy,List.map_inj_left,Prod.mk.injEq,Seen]

theorem key_eq {x y : Path X} (hx : x ∈ w.xs) (hy : y ∈ w.xs) (r) (p) (i) :
    s.key w r p i x = s.key w r p i y ↔ (s.Same i x y ∧ s.Seen p i x y) ∧
      s.reveal r i x.1 = s.reveal r i y.1 := by
  simp only [key,code_eq _ _ hx hy,Prod.mk.injEq,s.before_eq w hx hy]

theorem follows {i j : Nat} (hi : i ∈ s.times) (hj : j ∈ s.times) (lt : i < j)
    (p : Nat → Bool) (act : p (s.band i) = true) :
    Follows w.xs (s.event w p i) (s.event w p j) := by
  intro x hx y hy e
  obtain ⟨⟨a,_⟩,b⟩ := (s.before_eq w hx hy p j).mp e
  obtain ⟨c,u⟩ := b i ((s.prev_mem).mpr ⟨hi,lt,act⟩)
  simp only [Exposure.after,pair,Prod.mk.injEq,s.before_eq w hx hy]
  refine ⟨⟨⟨(s.refines _ hi _ hj lt _ (w.support x hx).1 _ (w.support y hy).1 a).1,u⟩,?_⟩,c⟩
  intro t ht
  obtain ⟨m,e,r⟩ := s.prev_mem.mp ht
  exact b _ (s.prev_mem.mpr ⟨m,Nat.lt_trans e lt,r⟩)

theorem edge {i : Nat} (hi : i ∈ s.times) {x y : Path X} (hx : x ∈ w.xs) (hy : y ∈ w.xs)
    (e : s.Same i x y) (lt : s.cell i x.1 < s.cell i y.1) :
    (s.label x.1).x < (s.label y.1).x ∧ s.F.edge (s.label x.1) (s.label y.1) = s.band i :=
  s.cross i hi x.1 (w.support x hx).1 y.1 (w.support y hy).1 e.1 _
    ((w.support x hx).2 i hi) (e.2.symm ▸ (w.support y hy).2 i hi) lt

end EH26.Laws.Source
