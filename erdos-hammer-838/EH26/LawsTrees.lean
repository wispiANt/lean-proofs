module

public import EH26.LawsLayer

/-! Tree properties for the old fixed-band law, the old mixed law
and the new register-revealing law. -/

@[expose] public section
namespace EH26.Laws.Source
open Erdos838.Core Erdos838.Extraction EH25.Geo Registers Registers.Process
variable {X Y : Type} {k d : Nat} (s : Source X k d) (w : s.Sample)
    (v : Layer w.xs Y s.F.q) (r : Bool)

def questions := (s.script w v r).pre s.times
def tree := compile (s.questions w v r) v.ys v.pos

theorem splits : (s.tree w v r).AtSplits
    (Separates (Across s.F (fun y => s.label (v.path y).1) v.band)) := by
  apply (s.script w v r).separates
  intro i hi x hx y hy e lt
  obtain ⟨b,u⟩ := (s.names w v r i hy hx).mp e
  change s.answer i (v.band x) (v.path x) < s.answer i (v.band y) (v.path y) at lt
  rw [b] at lt
  obtain ⟨p,q⟩ := s.crossing w r hi (v.valid x hx).1 (v.valid y hy).1 u.symm lt
  exact ⟨p,b.symm,q⟩

theorem few (T : Law Y) (ht : Occurs (s.tree w v r).trees T) :
    T.atoms.length ≤ EH25.Opt.cap k := by
  apply bounded _ _ _ (s.splits w v r) ht
  intro y hy
  obtain ⟨a,b⟩ := v.valid y (path_mem _ _ _ hy)
  exact ⟨s.legal _ (w.support _ a).1,b⟩

theorem leaf_odds {y : Y} (hy : y ∈ v.ys) :
    odds (s.questions w v r) v.ys v.pos y =
    prod s.times (s.factor w r (v.path y) (v.band y)) := by
  refine ((s.script w v r).full _ hy).trans ?_
  exact prod_eq _ _ _ (fun i _ => s.script_charge w v r i hy)

abbrev mixed := Layer.bands w.xs w.pos s.F.many

theorem mixed_mem {x : Path X} (hx : x ∈ w.xs) {j : Nat} (hj : j < s.F.q) :
    (x,j) ∈ (s.mixed w).ys :=
  List.mem_flatMap.mpr ⟨_,hx,List.mem_map.mpr ⟨_,List.mem_range.mpr hj,rfl⟩⟩

def fixedTests (j : Nat) :=
  if h : j < s.F.q then s.questions w (Layer.fixed w.xs w.pos j h) false else []

theorem fixed_few (j : Nat) (hj : j < s.F.q) (T : Law (Path X))
    (ht : Occurs (compile (s.fixedTests w j) w.xs w.pos).trees T) :
    T.atoms.length ≤ EH25.Opt.cap k := by
  rw [fixedTests,dif_pos hj] at ht
  exact s.few w (Layer.fixed w.xs w.pos j hj) false _ ht

theorem fixed_odds {j : Nat} (hj : j < s.F.q) {x : Path X} (hx : x ∈ w.xs) :
    odds (s.fixedTests w j) w.xs w.pos x = prod s.times (s.factor w false x j) := by
  rw [fixedTests,dif_pos hj]
  exact s.leaf_odds w (Layer.fixed w.xs w.pos j hj) false hx

end EH26.Laws.Source
