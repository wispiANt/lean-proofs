module

public import EH25.OptPlan

/-!
A finite type code. The ordered letters are 0,...,last. Boundary i lies
between i and i+1 and is opened at stage cut i, in decreasing stage order.
The block before stage j is labelled by its leftmost letter.
-/

@[expose] public section
namespace EH25.Opt
open Erdos838.Core

def sublists {α : Type} : List α → List (List α)
  | [] => [[]]
  | x::xs => let ss := sublists xs; ss ++ ss.map (x :: ·)

theorem sublists_iff {α : Type} {ys xs : List α} :
    ys ∈ sublists xs ↔ List.Sublist ys xs := by
  induction xs generalizing ys with
  | nil => simp [sublists]
  | cons x xs ih =>
    simp only [sublists,List.mem_append,List.mem_map,ih,List.sublist_cons_iff]
    grind

/-- Values of sign outside increasing triples have no semantic effect. -/
structure Code where
  last : Nat
  cut : Nat → Nat
  sign : Nat → Nat → Nat → Bool

namespace Code
variable (a : Code)

def Legal (k B : Nat) : Prop :=
  a.last < B ∧ ∀ i < a.last, 1 ≤ a.cut i ∧ a.cut i < k

def block (j : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => if j < a.cut i then i+1 else block j i

def edge (x : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => if x ≤ i then max (a.cut i) (edge x i) else 0

theorem block_le (j x : Nat) : a.block j x ≤ x := by
  induction x with
  | zero => exact Nat.le_refl _
  | succ i ih => rw [block]; split <;> omega

theorem edge_diag (x : Nat) : a.edge x x = 0 := by
  cases x with
  | zero => rfl
  | succ i => rw [edge, if_neg (by omega)]

theorem edge_le {x y : Nat} (h : x ≤ y) (j : Nat) :
    a.edge x y ≤ j ↔ ∀ i, x ≤ i → i < y → a.cut i ≤ j := by
  induction h with
  | refl => rw [a.edge_diag]; exact ⟨fun _ i h g => False.elim (by omega),fun _ => Nat.zero_le _⟩
  | @step i hi ih =>
    rw [edge,if_pos (show x ≤ i from hi),Nat.max_le]
    constructor
    · rintro ⟨u,v⟩ l hl hy
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hy) with rfl | ht
      · exact u
      · exact ih.mp v l hl ht
    · intro f
      exact ⟨f i hi (by omega),ih.mpr (fun l hl hy => f l hl (by omega))⟩

theorem edge_range {x y k B : Nat} (h : a.Legal k B) (hxy : x < y) (hy : y ≤ a.last) :
    1 ≤ a.edge x y ∧ a.edge x y < k := by
  have lo := (a.edge_le (Nat.le_of_lt hxy) _).mp (Nat.le_refl _) x (Nat.le_refl _) hxy
  have hi := (h.2 x (by omega)).1
  have hu : a.edge x y ≤ k-1 := by
    apply (a.edge_le (Nat.le_of_lt hxy) _).mpr
    intro i _ hi
    have := (h.2 i (by omega)).2
    omega
  have := (h.2 x (by omega)).2
  omega

/-- Agreement before j means no earlier separating boundary. -/
theorem same_block {x y : Nat} (h : x ≤ y) (j : Nat) :
    a.block j x = a.block j y ↔ a.edge x y ≤ j := by
  induction h with
  | refl => simp [a.edge_diag]
  | @step i hi ih =>
    rw [block,edge,if_pos (show x ≤ i from hi),Nat.max_le]
    have := a.block_le j x
    change x ≤ i at hi
    split <;> omega

theorem first_separation {x y : Nat} (h : x ≤ y) (j : Nat) (hj : 1 ≤ j) :
    a.edge x y = j ↔ a.block j x = a.block j y ∧ a.block (j-1) x ≠ a.block (j-1) y := by
  rw [a.same_block h, Ne, a.same_block h]
  omega

/-- The residual atom is the leftmost letter. -/
def rank : Option Nat → Nat
  | none => 0
  | some i => i+1

def letter : Nat → Option Nat
  | 0 => none
  | i+1 => some i

theorem rank_letter (i : Nat) : rank (letter i) = i := by cases i <;> rfl

theorem in_letters (B : Nat) (hb : 1 ≤ B) (x : Option Nat) :
    x ∈ padded (List.range (B-1)) ↔ rank x < B := by
  cases x <;> simp [padded,rank] <;> omega

def prior (j : Nat) (x : Option Nat) := letter (a.block j (rank x))

theorem prior_mem (B : Nat) (hb : 1 ≤ B) (j : Nat) (x : Option Nat)
    (hx : x ∈ padded (List.range (B-1))) : a.prior j x ∈ padded (List.range (B-1)) := by
  rw [in_letters B hb,prior,rank_letter]
  exact Nat.lt_of_le_of_lt (a.block_le j _) ((in_letters B hb x).mp hx)

/-- All consecutive triples have the requested sign. -/
def turns (s : Bool) : List Nat → Bool
  | x::y::z::xs => (a.sign x y z == s) && turns s (y::z::xs)
  | _ => true

def charges : List Nat → List Nat
  | x::y::xs => a.edge x y :: charges (y::xs)
  | _ => []

def runs (s : Bool) : List (List Nat) :=
  ((sublists (List.range (a.last+1))).filter (a.turns s)).map a.charges

def chains : Chains where
  cups := a.runs true
  caps := a.runs false

theorem mem_runs (s : Bool) (es : List Nat) :
    es ∈ a.runs s ↔ ∃ xs, List.Sublist xs (List.range (a.last+1)) ∧
      a.turns s xs = true ∧ a.charges xs = es := by
  simp only [runs,List.mem_map,List.mem_filter,sublists_iff]
  grind

theorem charges_length (xs : List Nat) : (a.charges xs).length = xs.length - 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      rw [charges,List.length_cons,ih]
      simp

theorem bounded {B : Nat} (h : a.last < B) : a.chains.bounded B := by
  have e : ∀ s es, es ∈ a.runs s → (es.length : Rat) ≤ B := by
    intro s es hes
    obtain ⟨xs,hxs,_,rfl⟩ := (a.mem_runs s es).mp hes
    have := hxs.length_le
    rw [List.length_range] at this
    rw [a.charges_length]
    exact Rat.natCast_le_natCast.mpr (by omega)
  exact ⟨e true,e false⟩

theorem charged_stages {k B : Nat} (h : a.Legal k B) (s : Bool) (es : List Nat)
    (hes : es ∈ a.runs s) (j : Nat) (hj : j ∈ es) : 1 ≤ j ∧ j < k := by
  obtain ⟨xs,hxs,ht,rfl⟩ := (a.mem_runs s es).mp hes
  clear hes ht
  induction xs with
  | nil => simp [charges] at hj
  | cons x xs ih =>
    cases xs with
    | nil => simp [charges] at hj
    | cons y ys =>
      rw [charges,List.mem_cons] at hj
      rcases hj with rfl | hj
      · have hs := List.Pairwise.sublist hxs List.pairwise_lt_range
        have hxy := (List.pairwise_cons.mp hs).1 y (by simp)
        have hy := List.mem_range.mp (hxs.subset (show y ∈ x::y::ys by simp))
        exact a.edge_range h hxy (by omega)
      · exact ih (List.sublist_of_cons_sublist hxs) hj

end Code
end EH25.Opt
