module

public import EH26.EnumSpecialize

/-! Interpreting flags in basis coordinates chosen from the unknown matrix. -/

@[expose] public section
namespace EH26.Sweep.Scalar.Field.Uni.R.Enum
open Std Lean.Grind

open Flags
variable {k d n : Nat}
noncomputable abbrev envM (m : Matrix R k d) := extend (ops R) m zeroEnv

def pad (v : Vec n) (i : Nat) := if h : i < n then v ⟨i,h⟩ else 0

noncomputable def value (m : Matrix R k d) (l : Block k d) (v : Vec l.length) :=
  combine (pick m l 0) (pad v) l.length

theorem value_add (m : Matrix R k d) (l : Block k d) (u v : Vec l.length) :
    value m l (Flags.plus u v) = value m l u + value m l v := by
  unfold value
  suffices ∀ n, combine (pick m l 0) (pad (Flags.plus u v)) n =
      combine (pick m l 0) (pad u) n + combine (pick m l 0) (pad v) n from this _
  intro n
  induction n with
  | zero => simp only [combine]; grind
  | succ n ih =>
    rw [combine,combine,combine,ih]
    simp only [pad,Flags.plus]
    split
    · rw [← add_rat]; grind
    · rw [show rat 0 = 0 from rfl]; grind

theorem value_scale (m : Matrix R k d) (l : Block k d) (a : Rat) (v : Vec l.length) :
    value m l (Flags.times a v) = rat a * value m l v := by
  unfold value
  suffices ∀ n, combine (pick m l 0) (pad (Flags.times a v)) n =
      rat a * combine (pick m l 0) (pad v) n from this _
  intro n
  induction n with
  | zero => simp only [combine]; grind
  | succ n ih =>
    rw [combine,combine,ih]
    simp only [pad,Flags.times]
    split
    · rw [← mul_rat]; grind
    · rw [show rat 0 = 0 from rfl]; grind

theorem value_zero (m : Matrix R k d) (l : Block k d) (h : Independent m l) (v : Vec l.length) :
    value m l v = 0 ↔ ∀ i, v i = 0 := by
  constructor
  · intro t i
    have z := h (pad v) t i i.isLt
    simpa [pad] using z
  · intro u
    suffices ∀ n, combine (pick m l 0) (pad v) n = 0 from this _
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [combine,ih]
      have z : pad v n = 0 := by simp [pad,u]
      rw [z,show rat 0 = 0 from rfl]; grind

noncomputable def basis (m : Matrix R k d) (l : Block k d) (h : Independent m l) :
    Basis (Fin l.length) R where
  indices := Sweep.finite _
  cast := rat
  dense _ _ := dense
  value := value m l
  injective := value_zero m l h
  additive := value_add m l
  linear := value_scale m l

def var (a : Coord k d) := Term.var 0 a.1 a.2
def linear (l : Block k d) (v : Vec l.length) : Nat → Term × Int
  | 0 => (.int 0,1)
  | i+1 =>
    let p := linear l v i
    let b := pad v i
    (.add (.mul p.1 (.int b.den)) (.mul (.int (b.num*p.2)) (pick (fun a c => var (a,c)) l (.int 0) i)),
      p.2 * b.den)

theorem linear_pos (l : Block k d) (v : Vec l.length) (n : Nat) :
    0 < cast (linear l v n).2 := by
  induction n with
  | zero => rw [linear,cast_one]; exact pos_one
  | succ i ih => rw [linear,cast_mul]; exact mul_pos ih (rat_den _)

theorem linear_eq (m : Matrix R k d) (l : Block k d) (v : Vec l.length) (n : Nat) :
    (linear l v n).1.eval (ops R) (envM m) =
      combine (pick m l 0) (pad v) n * cast (linear l v n).2 := by
  induction n with
  | zero =>
    change cast 0 = 0 * cast 1
    rw [cast_zero,Semiring.zero_mul]
  | succ i ih =>
    have p : (pick (fun a c => var (a,c)) l (.int 0) i).eval (ops R) (envM m) = pick m l 0 i := by
      simp only [pick]; split
      · simp [var,Term.eval,envM,extend]
      · rfl
    let r := linear l v i
    let b := pad v i
    rw [linear,combine,Term.eval,Term.eval,Term.eval,Term.eval,Term.eval,ih,p]
    change _ * cast b.den + cast (b.num*r.2) * pick m l 0 i =
      (_ + rat b * _) * cast (r.2 * b.den)
    rw [cast_mul,cast_mul]
    have e : rat b * cast b.den = cast b.num := rat_num _
    unfold r b at *
    grind

end EH26.Sweep.Scalar.Field.Uni.R.Enum
