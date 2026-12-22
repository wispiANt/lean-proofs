module

public import EH26.SweepCompile

/-! Compile simultaneous local and increasing-pair constraints, then
project arbitrary independent private witnesses. -/

@[expose] public section
namespace EH26.Sweep
open EH25.SweepCodes
variable {X Y V : Type}

structure Enum (X : Type) where
  list : List X
  all : ∀ x, x ∈ list

def Enum.prod (p : Enum X) (q : Enum Y) : Enum (X × Y) :=
  ⟨product p.list q.list, fun x => prod_mem (p.all x.1) (q.all x.2)⟩

namespace Pairs
variable [DecidableEq X] (a : Enum X) (one : X → Bool) (two : X → X → Bool)

def step (q : Bool × (X → Bool)) (x : X) : Bool × (X → Bool) :=
  (q.1 && one x && a.list.all (fun y => !q.2 y || two y x),
   fun y => decide (y = x) || q.2 y)

def machine : DFA X where
  Q := Bool × (X → Bool)
  size := 2 * 2^a.list.length
  cover := (coverList [true,false] (by intro b; cases b <;> simp)).prod
    (coverList _ a.all).subsets
  start := (true,fun _ => false)
  step := step a one two
  final := Prod.fst

def Good (xs : List X) :=
  (∀ x ∈ xs, one x = true) ∧ xs.Pairwise (fun x y => two x y = true)

theorem fromState (xs : List X) (ok : Bool) (seen : X → Bool) :
    (machine a one two).fromState (ok,seen) xs = true ↔
    ok = true ∧ Good one two xs ∧ ∀ x ∈ xs, ∀ y, seen y = true → two y x = true := by
  induction xs generalizing ok seen with
  | nil => simp [DFA.fromState,machine,Good]
  | cons x xs ih =>
    let next := step a one two (ok,seen) x
    change (machine a one two).fromState (next.1,next.2) xs = true ↔ _
    rw [ih]
    have test : (a.list.all (fun y => !seen y || two y x)) = true ↔
        ∀ y, seen y = true → two y x = true := by
      simp only [List.all_eq_true,a.all,true_implies,Bool.or_eq_true]
      exact forall_congr' fun y => by cases seen y <;> simp
    simp only [next,step,Bool.and_eq_true,test,Good,List.pairwise_cons,List.forall_mem_cons,
      Bool.or_eq_true,decide_eq_true_eq]
    grind

theorem correct (xs : List X) :
    (machine a one two).accepts xs = true ↔ Good one two xs := by
  simpa using! fromState a one two xs true (fun _ => false)

end Pairs

namespace Guess

def choose (a : Enum V) (x : X) (k : X × V → Bool) :=
  a.list.any fun v => k (x,v)

def someValue (x : X) (f : X × V → Prop) := ∃ v, f (x,v)

def forget (a : Enum V) (d : DFA (X × V)) : Reader X := ⟨d.back (choose a),false⟩

theorem forget_correct (a : Enum V) (d : DFA (X × V)) (xs : List X) :
    (forget a d).check xs = true ↔ Scan someValue xs (fun ys => d.accepts ys = true) := by
  exact d.back_correct (choose a) someValue (by simp [someValue,choose,a.all]) xs

theorem scan_map [Nonempty V] (is : List Nat) (nd : is.Nodup) (f : Nat → X)
    (goal : List (X × V) → Prop) :
    Scan someValue (is.map f) goal ↔ ∃ v : Nat → V, goal (is.map fun i => (f i,v i)) := by
  induction is generalizing goal with
  | nil =>
    obtain ⟨v⟩ := ‹Nonempty V›
    exact ⟨fun h => ⟨fun _ => v,h⟩, fun ⟨_,h⟩ => h⟩
  | cons i is ih =>
    obtain ⟨hi,nd⟩ := List.nodup_cons.mp nd
    simp only [List.map_cons,Scan,someValue,ih nd]
    constructor
    · rintro ⟨x,v,h⟩
      refine ⟨put v i x,?_⟩
      have e : (is.map fun j => (f j,put v i x j)) = (is.map fun j => (f j,v j)) := by
        apply List.map_congr_left
        intro j hj
        have ne : j ≠ i := by rintro rfl; contradiction
        simp [put,ne]
      rw [e]
      simpa [put] using h
    · exact fun ⟨v,h⟩ => ⟨v i,v,h⟩

end Guess

theorem pairs_range (R : Nat → Nat → Prop) (n : Nat) :
    (List.range n).Pairwise R ↔ ∀ i j, i < j → j < n → R i j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.pairwise_append,ih]
    simp only [List.pairwise_singleton,List.mem_range,List.forall_mem_singleton]
    grind

end EH26.Sweep
