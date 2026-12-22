module

public import EH25.SweepCodes

/-! Word automata for sweep games. Alphabets need not be finite.
The number of states is bounded without enumerating higher powersets at run time. -/

@[expose] public section
namespace EH26.Sweep
open EH25.SweepCodes

def Covered (Q : Type) (n : Nat) : Prop :=
  ∃ l : List Q, l.length ≤ n ∧ ∀ q, q ∈ l

variable {Q R X Y : Type} {m n : Nat}

theorem coverList (l : List Q) (h : ∀ q, q ∈ l) : Covered Q l.length :=
  ⟨l, Nat.le_refl _, h⟩

theorem Covered.prod (p : Covered Q m) (q : Covered R n) : Covered (Q × R) (m*n) := by
  obtain ⟨l,hl,al⟩ := p
  obtain ⟨r,hr,ar⟩ := q
  have len : (product l r).length = l.length * r.length := by
    clear hl al
    induction l with
    | nil => simp [product]
    | cons a l ih =>
      change ((r.map (Prod.mk a)) ++ product l r).length = _
      simp [ih,Nat.succ_mul,Nat.add_comm]
  exact ⟨product l r, len ▸ Nat.mul_le_mul hl hr, fun x => prod_mem (al x.1) (ar x.2)⟩

theorem Covered.subsets (p : Covered Q m) : Covered (Q → Bool) (2^m) := by
  classical
  obtain ⟨l,hl,al⟩ := p
  have len : (boolMaps l).length = 2^l.length := by
    clear hl al
    induction l with
    | nil => simp [boolMaps]
    | cons a l ih => simp [boolMaps,ih,Nat.pow_succ,Nat.mul_two]
  exact ⟨boolMaps l, len ▸ Nat.pow_le_pow_right (by decide) hl, maps_full l al⟩

structure DFA (X : Type) where
  Q : Type
  size : Nat
  cover : Covered Q size
  start : Q
  step : Q → X → Q
  final : Q → Bool

namespace DFA
variable (d : DFA X)

def read (q : d.Q) (xs : List X) := xs.foldl d.step q

def fromState (q : d.Q) (xs : List X) := d.final (d.read q xs)
def accepts (xs : List X) := d.fromState d.start xs

@[simp] theorem read_nil (q : d.Q) : d.read q [] = q := rfl

@[simp] theorem read_cons (q : d.Q) (x : X) (xs : List X) :
    d.read q (x::xs) = d.read (d.step q x) xs := rfl

theorem read_append (q : d.Q) (xs ys : List X) :
    d.read q (xs ++ ys) = d.read (d.read q xs) ys := List.foldl_append

def combine (e : DFA X) (op : Bool → Bool → Bool) : DFA X where
  Q := d.Q × e.Q
  size := d.size * e.size
  cover := d.cover.prod e.cover
  start := (d.start,e.start)
  step q x := (d.step q.1 x, e.step q.2 x)
  final q := op (d.final q.1) (e.final q.2)

@[simp] theorem combine_accepts (e : DFA X) (op : Bool → Bool → Bool) (xs : List X) :
    (d.combine e op).accepts xs = op (d.accepts xs) (e.accepts xs) := by
  have aux (q : d.Q) (r : e.Q) : (d.combine e op).read (q,r) xs = (d.read q xs,e.read r xs) := by
    induction xs generalizing q r with
    | nil => rfl
    | cons x xs ih => exact ih (d.step q x) (e.step r x)
  unfold accepts fromState
  rw [show (d.combine e op).start = (d.start,e.start) from rfl,aux]
  rfl

end DFA

/-- Local transition games viewed as predicate transformers. -/
def Scan (wp : X → (Y → Prop) → Prop) : List X → (List Y → Prop) → Prop
  | [], goal => goal []
  | x::xs, goal => wp x (fun y => Scan wp xs (fun ys => goal (y::ys)))

namespace DFA
variable (d : DFA Y)

/-- A winning set of incoming automaton states, computed from the right.
The move at this position precedes its answer even though the states are
computed in reverse. -/
def back (wp : X → (Y → Bool) → Bool) : DFA X where
  Q := d.Q → Bool
  size := 2 ^ d.size
  cover := d.cover.subsets
  start := d.final
  step ok x q := wp x (fun y => ok (d.step q y))
  final ok := ok d.start

theorem back_correct (wp : X → (Y → Bool) → Bool) (pre : X → (Y → Prop) → Prop)
    (h : ∀ x f, wp x f = true ↔ pre x (fun y => f y = true)) (xs : List X) :
    (d.back wp).accepts xs.reverse = true ↔ Scan pre xs (fun ys => d.accepts ys = true) := by
  have aux (q : d.Q) : (d.back wp).read d.final xs.reverse q = true ↔
      Scan pre xs (fun ys => d.fromState q ys = true) := by
    induction xs generalizing q with
    | nil => rfl
    | cons x xs ih =>
      erw [List.reverse_cons,read_append,read_cons,read_nil,Scan]
      change wp x (fun y => (d.back wp).read d.final xs.reverse (d.step q y)) = true ↔ _
      rw [h]
      exact iff_of_eq (congrArg (pre x) (funext fun y => propext (ih (d.step q y))))
  exact aux d.start

def flip : DFA Y := d.back (fun x f => f x)

@[simp] theorem flip_accepts (xs : List Y) :
    d.flip.accepts xs = d.accepts xs.reverse := by
  have aux (ys : List Y) (goal : List Y → Prop) :
      Scan (fun (x : Y) f => f x) ys goal ↔ goal ys := by
    induction ys generalizing goal with
    | nil => rfl
    | cons y ys ih => exact ih (fun zs => goal (y::zs))
  have e := d.back_correct (fun (x : Y) f => f x) (fun x f => f x)
    (fun _ _ => Iff.rfl) xs.reverse
  rw [List.reverse_reverse,aux] at e
  exact Bool.eq_iff_iff.mpr e

end DFA
end EH26.Sweep
