module

public import EH26.Search57

/-! Interleave proposals with the algebraic search. Each description
retains its scalar constraints, independence blocks, older word tests and
bounded pivot tasks. The extra ranked program is tested over every word. -/

@[expose] public section
namespace EH26.Frame.Search57
open Sweep.Scalar Sweep.Scalar.Field.Uni R.Enum
open Geo.Words.Game.Translate.Script EH25.Opt
open Valued.Indexed.Flat (close color)
variable {B : Type}

structure Description (B : Type) where
  base : Pattern
  localTests : Oracle (Fin base.alphabet) B
  program : Program B

namespace Description
variable (s : Description B)

def choices := propose (Sweep.finite s.base.alphabet) s.localTests 0 s.program

def extend (d : Choice (Fin s.base.alphabet)) : Pattern :=
  {s.base with scalar := .both s.base.scalar d.test, words := close d.word :: s.base.words}

def Accepts (x : s.base.Data) :=
  s.base.Valid x ∧ ∀ n, 0 < n → ∀ c : Nat → Fin s.base.alphabet, ∀ i : Fin n,
    run (Sweep.finite s.base.alphabet) s.localTests (envM x) (color c) s.program (fun _ => i)

theorem extend_iff {d : Choice (Fin s.base.alphabet)} (h : d ∈ s.choices) (x : s.base.Data) :
    (s.extend d).Valid x ↔ d.test.holds (ops R) (envM x) ∧ s.Accepts x := by
  simp only [Pattern.Valid,Pattern.WordOK,extend,Sentence.holds,List.forall_mem_cons,Accepts]
  constructor
  · rintro ⟨⟨a,b⟩,l,wv,k⟩
    obtain ⟨w,v⟩ := List.forall_mem_cons.mp wv
    exact ⟨b,⟨a,l,v,k⟩,fun n hn c => (closed _ _ _ c _ d h b).mp (w n hn c)⟩
  rintro ⟨b,⟨a,l,v,k⟩,w⟩
  exact ⟨⟨a,b⟩,l,List.forall_mem_cons.mpr ⟨fun n hn c => (closed _ _ _ c _ d h b).mpr (w n hn c),v⟩,k⟩

theorem complete (x : s.base.Data) :
    s.Accepts x ↔ ∃ d ∈ s.choices, (s.extend d).Valid x := by
  constructor
  · intro h
    obtain ⟨d,m,b⟩ := exists_choice (Sweep.finite s.base.alphabet) s.localTests (envM x) s.program 0
    exact ⟨d,m,(s.extend_iff m x).mpr ⟨b,h⟩⟩
  rintro ⟨d,m,b⟩
  exact ((s.extend_iff m x).mp b).2

end Description

/-- The outer syntax parser can reject ill-formed descriptions. One
additional index selects the guessed truth table, independently of the
algebraic number field and the outer syntax. -/
abbrev Parser (B : Type) := (u : Family) → Proposal u → List Nat → Option (Description B)

variable (parse : Parser B)

def decoder : Assemble.Decoder := fun u q xs =>
  xs.head?.bind fun i => (parse u q xs.tail).bind fun s => s.choices[i]?.map s.extend

theorem decoder_iff (u : Family) (q : Proposal u) :
    (∃ xs p, decoder parse u q xs = some p ∧ ∃ x, p.Valid x) ↔
    ∃ ys s, parse u q ys = some s ∧ ∃ x, s.Accepts x := by
  constructor
  · rintro ⟨xs,p,h,x,v⟩
    simp only [decoder,Option.bind_eq_some_iff,Option.map_eq_some_iff] at h
    obtain ⟨i,_,s,e,d,m,rfl⟩ := h
    exact ⟨_,s,e,x,(s.complete x).mpr ⟨d,List.mem_of_getElem? m,v⟩⟩
  rintro ⟨ys,s,e,x,v⟩
  obtain ⟨d,m,h⟩ := (s.complete x).mp v
  obtain ⟨i,b,k⟩ := List.mem_iff_getElem.mp m
  exact ⟨i::ys,s.extend d,by simp [decoder,e,List.getElem?_eq_getElem b,k],x,h⟩

theorem seen_iff (u : Family) :
    Cofinal.Seen (Assemble.yes (decoder parse)) u ↔
    ∃ q ∈ proposals u, ∃ ys s, parse u q ys = some s ∧ ∃ x, s.Accepts x := by
  rw [Assemble.yes_iff]
  exact exists_congr fun q => and_congr_right fun _ => decoder_iff parse u q

end EH26.Frame.Search57
