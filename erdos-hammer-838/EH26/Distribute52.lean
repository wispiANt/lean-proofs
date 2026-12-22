module

public import EH26.Roles52

/-! Expand a tape term against one word of slots per role. A predicate
closed under addition lets us distribute products without materializing
a list of summands. Missing positions and unused tape entries read zero. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Lead52
open Std Lean.Grind Trajectory Place49
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
variable {F X A : Type} [Lean.Grind.Field F] [LT F] {n : Nat}

def degree : Term → Nat
  | .int _ => 0
  | .var .. => 1
  | .add t u => max (degree t) (degree u)
  | .mul t u => degree t + degree u

abbrev Words (n : Nat) := Fin n → List Place49.Slot

def legal (s : Schedule A) (m : Nat) (w : Words n) :=
  ∀ r, w r ⊆ cells s ∧ (w r).length ≤ m

def piece (u : Fin n → Tape F) (w : Words n) (z : Int) (rs : List (Fin n)) :=
  rs.foldr (fun r a => evalWord (u r) (w r) * a) ((ops F).int z : F)

theorem scale (u : Fin n → Tape F) (w : Words n) (a b : Int) (rs : List (Fin n)) :
    piece u w (a*b) rs = piece u w a rs * (ops F).int b := by
  induction rs with
  | nil => exact Ring.intCast_mul _ _
  | cons r rs ih =>
    unfold piece at *
    simp only [List.foldr_cons,ih,Semiring.mul_assoc]

theorem avoid (u : Fin n → Tape F) (w : Words n) (z : Int) (rs : List (Fin n))
    (r : Fin n) (a : Place49.Slot) (miss : r ∉ rs) :
    piece u (put w r (a::w r)) z rs = piece u w z rs := by
  induction rs with
  | nil => rfl
  | cons i is ih =>
    simp only [List.mem_cons,_root_.not_or] at miss
    unfold piece at *
    simp only [List.foldr_cons,put_miss _ _ _ miss.1,ih miss.2]

theorem insert (u : Fin n → Tape F) (w : Words n) (z : Int) (rs : List (Fin n))
    (r : Fin n) (a : Place49.Slot) (nd : rs.Nodup) (mem : r ∈ rs) :
    piece u (put w r (a::w r)) z rs = piece u w z rs * u r a.1 a.2 := by
  induction rs with
  | nil => contradiction
  | cons i is ih =>
    obtain ⟨miss,nd⟩ := List.nodup_cons.mp nd
    change evalWord _ _ * piece _ _ _ is = evalWord _ _ * piece _ _ _ is * _
    by_cases h : r = i
    · subst i
      rw [put_hit,evalWord,avoid _ _ _ _ _ _ miss]
      grind
    rw [put_miss _ _ _ h,ih nd ((List.mem_cons.mp mem).resolve_left h)]
    grind

theorem empty_piece (u : Fin n → Tape F) (rs : List (Fin n)) :
    piece u (fun _ => []) 1 rs = 1 := by
  induction rs with
  | nil => exact Ring.intCast_one
  | cons i is ih =>
    change 1 * piece _ _ _ is = _
    exact (Semiring.one_mul _).trans ih

variable (s : Schedule A) (u : X → Fin n → Tape F)
    (typed : ∀ x r, Typed s (u x r))

def obs (t : Term) (x : X) := t.eval (ops F) (read (List.ofFn (u x)))

end EH26.Frame.Lead52
