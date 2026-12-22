module

public import EH26.EnumLists

/-! Dovetailing the finite descriptions. Malformed root and degree
claims are rejected by the Boolean test itself. -/

@[expose] public section
namespace EH26.Sweep.Scalar.Field.Uni.R.Enum
open Std Lean.Grind

variable {α : Type} {k d : Nat}
def vectors (s : Stages α) : (n : Nat) → Stages (Fin n → α)
  | 0 => ⟨fun _ => [fun i => Fin.elim0 i],fun f => ⟨0,fun _ _ =>
      List.mem_singleton.mpr (funext fun i => Fin.elim0 i)⟩⟩
  | n+1 => (s.pair (vectors s n)).image (fun a => Fin.cases a.1 a.2) (fun f =>
      ⟨(f 0,fun i => f i.succ),by funext i; cases i using Fin.cases <;> simp⟩)

def lists (s : Stages α) : Stages (List α) where
  atStage m := (List.range (m+1)).flatMap fun n => ((vectors s n).atStage m).map List.ofFn
  cover l := by
    obtain ⟨b,h⟩ := (vectors s l.length).cover l.get
    exact ⟨b+l.length,fun n hn => List.mem_flatMap.mpr
      ⟨l.length,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨l.get,h _ (by omega),by apply List.ext_getElem <;> simp⟩⟩⟩

def generators : Stages Generator :=
  ((lists Stages.int).pair (Stages.rational.pair (Stages.rational.pair Stages.int))).image
    (fun z => ⟨⟨z.1,z.2.1,z.2.2.1⟩,z.2.2.2⟩) (fun g =>
      ⟨(g.iso.coeff,g.iso.lower,g.iso.upper,g.offset),rfl⟩)

abbrev Description (k d : Nat) := (g : Generator) × Matrix (Vec g.dim) k d

def tables (g : Generator) (k d : Nat) : Stages (Matrix (Vec g.dim) k d) :=
  vectors (vectors (vectors Stages.rational g.dim) d) k

def descriptions (k d : Nat) : Stages (Description k d) where
  atStage n := (generators.atStage n).flatMap fun g =>
    ((tables g k d).atStage n).map fun m => ⟨g,m⟩
  cover := by
    rintro ⟨g,m⟩
    obtain ⟨N,u⟩ := generators.cover g
    obtain ⟨M,v⟩ := (tables g k d).cover m
    exact ⟨N+M,fun n hn => List.mem_flatMap.mpr ⟨g,u n (by omega),
      List.mem_map.mpr ⟨m,v n (by omega),rfl⟩⟩⟩

def yes (p : Sentence) (ls : List (Block k d)) (n : Nat) :=
  ((descriptions k d).atStage n).any (fun z => probe p ls z.1 z.2)

theorem yes_iff (p : Sentence) (ls : List (Block k d)) :
    (∃ n, yes p ls n = true) ↔
      ∃ m : Matrix R k d, Meets p ls m ∧ ∀ i j, Algebraic (m i j) := by
  simp only [yes,List.any_eq_true,← feasible]
  constructor
  · rintro ⟨_,z,_,h⟩; exact ⟨_,_,h⟩
  · rintro ⟨g,v,h⟩
    obtain ⟨N,t⟩ := (descriptions k d).cover ⟨g,v⟩
    exact ⟨N,⟨g,v⟩,t N (Nat.le_refl _),h⟩

end EH26.Sweep.Scalar.Field.Uni.R.Enum
