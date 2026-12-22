module

public import EH26.Answer70
public import EH26.Chart70

/-! Enumerate every finite physical comparison table. Both pivot sides
read the same physical table. Validation is independent of word length. -/

@[expose] public section
namespace EH26.Frame.OrderWire71
open Sweep Scalar.Field.Uni.R.Enum.Code
open Order69 (Label)
variable {a : Nat}

def labels (a : Nat) : Sweep.Enum (Label a) :=
  ⟨(List.finRange a).map Sum.inl ++ (List.finRange a).map Sum.inr,by
    intro x; cases x <;> simp [Word53.listed]⟩

def check (o : Pivot.OrderTable (Label a)) := Pivot.valid Flags.rational o (labels a)

theorem checked (o : Pivot.OrderTable (Label a)) : check o = true ↔ Truth70.Valid o :=
  Pivot.valid_iff _ _ _

abbrev Entry (a : Nat) := Bool × Label a × Label a × Ordering

def catalog (a : Nat) : List (Entry a) :=
  [false,true].flatMap fun s => (labels a).list.flatMap fun i =>
    (labels a).list.flatMap fun j => [Ordering.lt,.eq,.gt].map fun t => (s,i,j,t)

theorem mem (e : Entry a) : e ∈ catalog a := by
  obtain ⟨s,i,j,t⟩ := e
  cases s <;> cases t <;> simp [catalog,(labels a).all]

local instance (a : Nat) : BEq (Entry a) := ⟨fun x y => decide (x = y)⟩
local instance (a : Nat) : LawfulBEq (Entry a) where
  eq_of_beq := of_decide_eq_true
  rfl := by intro x; exact decide_eq_true rfl

def decode (ns : List Nat) : Pivot.OrderTable (Label a) := fun s i j t =>
  ns.contains ((catalog a).idxOf (s,i,j,t))

private theorem get_idx {α : Type} [BEq α] [LawfulBEq α] {p : α} {xs : List α} (h : p ∈ xs) :
    xs[xs.idxOf p]? = some p := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases e : x = p
    · subst x; simp
    · simp [List.idxOf_cons,show (x == p) = false from beq_eq_false_iff_ne.mpr e,ih ((List.mem_cons.mp h).resolve_left (Ne.symm e))]

theorem full (o : Pivot.OrderTable (Label a)) : ∃ ns, decode ns = o := by
  let xs := catalog a
  let ys := xs.filter fun p => o p.1 p.2.1 p.2.2.1 p.2.2.2
  refine ⟨ys.map xs.idxOf,?_⟩
  funext s i j t
  let e : Entry a := (s,i,j,t)
  apply Bool.eq_iff_iff.mpr
  change (ys.map xs.idxOf).contains (xs.idxOf e) = true ↔ _
  rw [List.contains_iff_mem,List.mem_map]
  constructor
  · rintro ⟨p,hp,eq⟩
    have h : p = e := by
      have g := congrArg (fun k => xs[k]?) eq
      exact Option.some.inj ((get_idx (mem p)).symm.trans (g.trans (get_idx (mem e))))
    subst p
    exact (List.mem_filter.mp hp).2
  · intro h
    exact ⟨e,List.mem_filter.mpr ⟨mem e,h⟩,rfl⟩

end EH26.Frame.OrderWire71
