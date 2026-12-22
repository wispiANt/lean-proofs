module

public import EH26.EnumPower

/-! Rational vectors in a certified power basis. Clear denominators
before consulting the real-root sign oracle. -/

@[expose] public section
namespace EH26.Sweep.Scalar.Field.Uni.R.Enum
open Std Lean.Grind

open EH26.Sweep.Flags
abbrev Vec (n : Nat) := Fin n → Rat
variable {n : Nat}

def clear : (n : Nat) → Vec n → Z × Int
  | 0, _ => ([],1)
  | n+1,v =>
    let z := clear n (fun i => v i.succ)
    ((v 0).num*z.2 :: zscale (v 0).den z.1, (v 0).den*z.2)

noncomputable def read (x : R) : (n : Nat) → Vec n → R
  | 0, _ => 0
  | n+1,v => rat (v 0) + x * read x n (fun i => v i.succ)

theorem clear_len (n : Nat) (v : Vec n) : (clear n v).1.length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [clear,List.length_cons,scale_length,ih]

theorem clear_pos (n : Nat) (v : Vec n) : 0 < cast (clear n v).2 := by
  induction n with
  | zero => rw [clear,cast_one]; exact pos_one
  | succ n ih => rw [clear,cast_mul]; exact mul_pos (rat_den _) (ih _)

theorem clear_eq (x : R) (n : Nat) (v : Vec n) :
    val (clear n v).1 x = read x n v * cast (clear n v).2 := by
  induction n with
  | zero => rw [clear,read,nil]; grind
  | succ n ih =>
    rw [clear,cons,read,scale_val,cast_mul,cast_mul,ih]
    have z : rat (v 0) * cast (v 0).den = cast (v 0).num := rat_num _
    grind

theorem read_add (x : R) (n : Nat) (v w : Vec n) :
    read x n (Flags.plus v w) = read x n v + read x n w := by
  induction n with
  | zero => simp only [read]; grind
  | succ n ih =>
    rw [read,read,read]
    rw [show (fun i : Fin n => Flags.plus v w i.succ) =
      Flags.plus (fun i => v i.succ) (fun i => w i.succ) from rfl,ih]
    rw [show Flags.plus v w 0 = v 0 + w 0 from rfl,← add_rat]
    grind

theorem read_scale (x : R) (n : Nat) (q : Rat) (v : Vec n) :
    read x n (Flags.times q v) = rat q * read x n v := by
  induction n with
  | zero => simp only [read]; grind
  | succ n ih =>
    rw [read,read]
    rw [show (fun i : Fin n => Flags.times q v i.succ) = Flags.times q (fun i => v i.succ) from rfl,ih]
    change rat (q * v 0) + _ = _
    rw [← mul_rat]
    grind

theorem read_zero (x : R) (n : Nat) : read x n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [read,ih,show rat 0 = 0 from rfl]; grind

theorem clear_zero (n : Nat) (v : Vec n) (h : polynomial (clear n v).1 = 0) : ∀ i, v i = 0 := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    let w : Vec n := fun i => v i.succ
    let z := clear n w
    change P.H (cast ((v 0).num * z.2) :: (zscale (v 0).den z.1).map cast) = 0 at h
    obtain ⟨a,b⟩ := P.split_zero.mp h
    have r : rat (v 0) * cast (v 0).den = cast (v 0).num := rat_num _
    rw [cast_mul,← r] at a
    have p : 0 < cast z.2 := clear_pos _ _
    have t : 0 < cast (v 0).den := rat_den _
    have q : rat (v 0) = rat 0 := by
      have aa := (Lean.Grind.Field.of_mul_eq_zero a).resolve_right (by grind)
      exact (Lean.Grind.Field.of_mul_eq_zero aa).resolve_right (by grind)
    have j : v 0 = 0 := by have := lt_rat (v 0) 0; have := lt_rat 0 (v 0); grind
    have g : polynomial z.1 = 0 := by
      apply P.ext; intro y
      have f : val (zscale (v 0).den z.1) y = 0 := congrArg (fun p : P R => p y) b
      rw [scale_val] at f
      change val _ _ = 0
      exact (Lean.Grind.Field.of_mul_eq_zero f).resolve_left (by grind)
    intro i
    exact Fin.cases j (ih w g) i

theorem independent {x : R} {p : Z} (m : Minimal x p) (l : n < p.length) (v : Vec n) :
    read x n v = 0 ↔ ∀ i, v i = 0 := by
  constructor
  · intro h
    apply clear_zero
    apply Classical.byContradiction; intro k
    have := m.2 (clear n v).1 ⟨k,by rw [clear_eq,h,Semiring.zero_mul]⟩
    rw [clear_len] at this; omega
  · intro h
    rw [show v = fun _ => 0 from funext h]
    exact read_zero x n

end EH26.Sweep.Scalar.Field.Uni.R.Enum
