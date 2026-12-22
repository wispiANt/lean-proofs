module

public import EH25.OptUnique
public import EH26.SpeedSigns

/-!
A catalog from any order-preserving reduction of the code universe.
Choose only occupied types. For each such type use just the initial
segment corresponding to its multiplicity.
-/

@[expose] public section
namespace EH26.Speed
open EH25.Opt EH26.Compress

abbrev Source := Nat → List Code

def full : Source := fun k => Code.codes k (cap k)
def screened : Source := fun k => codes k (cap k)

def Source.Sound (u : Source) := ∀ k, (u k).Sublist (full k)

def Source.Covers (u : Source) (marked : Family → Prop) :=
  ∀ k, 8 ≤ k → ∀ a ∈ Family.all k, marked a → ∀ c ∈ a.types, c ∈ u k

def families (u : Source) (k : Nat) :=
  ((short k (u k)).filter fun xs => !xs.isEmpty).map (Family.mk k)

theorem families_iff {u : Source} {k : Nat} {a : Family} :
    a ∈ families u k ↔
      a.k = k ∧ a.types.Sublist (u k) ∧ a.types ≠ [] ∧ a.types.length ≤ k := by
  cases a
  simp only [families,List.mem_map,List.mem_filter,short_iff,Family.mk.injEq]
  grind

end EH26.Speed
