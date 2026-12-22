module

public import EH26.Place49Input

/-! Use words of variables for monomials. This permits
redundant entries, which the rank stage already handles. The alphabet
is exactly the finite schedule of unpadded tape slots. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Place49
open Std Trajectory Gap45 EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
variable {A B F : Type} [Lean.Grind.Field F] [LT F]
  {s : Schedule A} {l : Round A B} {T : EndTest B} {c : Index → B} {v : Index → Tape F}

abbrev Slot := Nat × Nat

def words (α : List Slot) : Nat → List (List Slot)
  | 0 => [[]]
  | d+1 => [] :: α.flatMap (fun t => (words α d).map (t :: ·))

theorem word_mem (α : List Slot) (d : Nat) (w : List Slot) (sub : w ⊆ α)
    (len : w.length ≤ d) : w ∈ words α d := by
  induction d generalizing w with
  | zero =>
    rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero len)]
    exact .head _
  | succ d ih =>
    cases w with
    | nil => exact .head _
    | cons x w =>
      exact .tail _ (List.mem_flatMap.mpr ⟨x,sub (.head _),
        List.mem_map.mpr ⟨w,ih _ (fun _ m => sub (.tail _ m)) (Nat.le_of_succ_le_succ len),rfl⟩⟩)

def atom (s : Schedule A) : Slot → Term
  | (0,j) => .var 1 0 j
  | (d+1,j) => .var 0 0 ((cells s).idxOf (d,j))

def product (s : Schedule A) : List Slot → Term
  | [] => .int 1
  | t::ts => .mul (atom s t) (product s ts)

def width (s : Schedule A) (d : Nat) := (words (cells s) d).length

def terms (s : Schedule A) (l : Round A B) (d : Nat) :
    Fin (width (.play s l) d) → Term :=
  fun i => product s ((words (cells (.play s l)) d).get i)

theorem unit (s : Schedule A) (l : Round A B) (d : Nat) : ∃ j, terms s l d j = .int 1 := by
  obtain ⟨i,m⟩ := List.mem_iff_get.mp (word_mem (cells (.play s l)) d [] (by simp) (by simp))
  exact ⟨i,by erw [terms,m]; rfl⟩

def evalWord (a : Tape F) : List Slot → F
  | [] => 1
  | t::ts => a t.1 t.2 * evalWord a ts

theorem looked {x : Slot} {xs : List Slot} (m : x ∈ xs) :
    xs[xs.idxOf x]? = some x := by
  induction xs with
  | nil => contradiction
  | cons y xs ih =>
    by_cases h : y = x
    · subst y; simp
    have t := (List.mem_cons.mp m).resolve_left (Ne.symm h)
    simpa [List.idxOf_cons,show (y == x) = false by simpa using h] using ih t

def row (s : Schedule A) (a : Tape F) : Env F :=
  fun d _ j => if d = 0 then flat s a j else a 0 j

theorem atom_ok (a : Tape F) (t : Slot) (h : t ∈ cells (.play s l)) :
    (atom s t).eval (ops F) (row s a) = a t.1 t.2 := by
  match t with
  | (0,j) => rfl
  | (d+1,j) =>
    have m : (d,j) ∈ cells s := by simpa [cells] using h
    simp [atom,Term.eval,row,flat,looked m]

theorem product_ok (a : Tape F) (w : List Slot) (h : w ⊆ cells (.play s l)) :
    (product s w).eval (ops F) (row s a) = evalWord a w := by
  induction w with
  | nil => exact Lean.Grind.Ring.intCast_one
  | cons t w ih =>
    rw [product,Term.eval,atom_ok a t (h (.head _)),ih (fun _ m => h (.tail _ m))]
    rfl

end EH26.Frame.Place49
