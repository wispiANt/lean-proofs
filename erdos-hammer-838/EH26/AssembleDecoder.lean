module

public import EH26.AssembleProbe
public import EH26.AssembleStages
public import EH26.EnumRender
public import EH26.TranslateCandidates

/-! The executable part touches only the finite chronological and
slope tables, the proposed pattern syntax and the algebraic checker.
The noncomputable semantic presentation stays in proofs. -/

@[expose] public section
namespace EH26.Assemble
open EH25.Opt EH26.Geo.Words.Game EH26.Trajectory
open EH26.Sweep.Scalar.Field.Uni.R.Enum
open Translate.Script (Proposal proposals)

abbrev Decoder := (a : Family) → Proposal a → List Nat → Option Pattern

variable (d : Decoder)

def parse (a : Family) : List Nat → Option Pattern
  | [] => none
  | i::xs => (proposals a)[i]?.bind fun t => d a t xs

theorem parse_iff (a : Family) (p : Pattern) :
    (∃ l, parse d a l = some p) ↔
      ∃ t ∈ proposals a, ∃ xs, d a t xs = some p := by
  constructor
  · rintro ⟨_|⟨i,xs⟩,h⟩
    · contradiction
    rw [parse,Option.bind_eq_some_iff] at h
    obtain ⟨t,m,k⟩ := h
    exact ⟨t,List.mem_of_getElem? m,xs,k⟩
  · rintro ⟨t,m,xs,k⟩
    obtain ⟨i,b,e⟩ := List.mem_iff_getElem.mp m
    exact ⟨i::xs,by rw [parse,List.getElem?_eq_getElem b,e]; exact k⟩

def yes (a : Family) (i : Nat) := Stream.run (parse d) a i

theorem yes_iff (a : Family) :
    Cofinal.Seen (yes d) a ↔ ∃ t ∈ proposals a, ∃ xs p, d a t xs = some p ∧ ∃ m, p.Valid m := by
  unfold Cofinal.Seen yes
  rw [Stream.run_iff]
  constructor
  · rintro ⟨l,p,h,v⟩
    obtain ⟨t,m,xs,k⟩ := (parse_iff d a p).mp ⟨l,h⟩
    exact ⟨t,m,xs,p,k,v⟩
  · rintro ⟨t,m,xs,p,k,v⟩
    obtain ⟨l,e⟩ := (parse_iff d a p).mpr ⟨t,m,xs,k⟩
    exact ⟨l,p,e,v⟩

end EH26.Assemble
