module

public import EH26.EnumCodec

/-! A complete positive search for real descriptions with scalar,
independence, word and unbounded pivot tests sharing the same data. -/

@[expose] public section
namespace EH26.Sweep.Scalar.Field.Uni.R.Enum
open Std Lean.Grind

structure Pattern where
  rows : Nat
  cols : Nat
  alphabet : Nat
  scalar : Sentence
  lists : List (Block rows cols)
  words : List (Formula (Fin alphabet))
  pivots : List ((l : Block rows cols) × PivotTask alphabet l.length)

namespace Pattern
variable (r : Pattern)
abbrev Data := Matrix R r.rows r.cols

def blocks := r.lists ++ r.pivots.map Sigma.fst

def body := Sentence.both r.scalar (Sentence.all r.pivots fun u => pivot u.1 u.2)

def WordOK := ∀ p ∈ r.words, ∀ n, 0 < n → ∀ c, Formula.holds n c (fun _ => n) p

def Valid (m : r.Data) := r.scalar.holds (ops R) (envM m) ∧
    (∀ l ∈ r.lists, Independent m l) ∧ r.WordOK ∧
    ∀ u ∈ r.pivots, ∃ h : Independent m u.1, u.2.Valid (direction u.1 m h)

def testWords := r.words.all (fun p => p.decideAll (Sweep.finite r.alphabet))

def trial (n : Nat) := r.testWords && Code.trial r.body r.blocks n

theorem testWords_iff : r.testWords = true ↔ r.WordOK := by
  simp only [testWords,List.all_eq_true,Formula.decideAll_iff,WordOK]

theorem valid_iff (m : r.Data) :
    r.Valid m ↔ r.WordOK ∧ Meets r.body r.blocks m := by
  simp only [Valid,Meets,body,blocks,Sentence.holds,Sentence.all_iff,List.forall_mem_append,
    List.forall_mem_map]
  constructor
  · rintro ⟨g,h,w,k⟩
    refine ⟨w,⟨g,fun u e => ?_⟩,h,fun u e => (k u e).choose⟩
    obtain ⟨z,v⟩ := k u e
    exact (pivot_iff _ m z _).mpr v
  · rintro ⟨w,⟨g,v⟩,h,z⟩
    exact ⟨g,h,w,fun u e => ⟨z u e,(pivot_iff _ m _ _).mp (v u e)⟩⟩

theorem trial_iff : (∃ n, r.trial n = true) ↔ ∃ m, r.Valid m := by
  simp only [trial,Bool.and_eq_true,testWords_iff,valid_iff,_root_.exists_and_left,Code.trial_iff]

end Pattern

end EH26.Sweep.Scalar.Field.Uni.R.Enum
