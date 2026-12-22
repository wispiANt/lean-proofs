module

public import EH26.SweepFlags
public import Erdos838.Group

/-! Encode paired leading-coefficient problems as rational column spans.
Each legal underlying occurrence can receive any rational multiplier. -/

@[expose] public section
namespace EH26.Sweep.Pivot
open Erdos838.Group Flags
variable {A r : Nat} {D L I : Type}

scoped instance : Zero (Coef I) := ⟨fun _ => 0⟩
scoped instance : Add (Coef I) := ⟨plus⟩
scoped instance : Sub (Coef I) := ⟨fun x y i => x i - y i⟩
scoped instance : Laws (Coef I) where
  assoc x y z := by funext i; change (x i + y i) + z i = x i + (y i + z i); grind
  comm x y := by funext i; change x i + y i = y i + x i; grind
  zero x := by funext i; change x i + 0 = x i; grind
  undo x y := by funext i; change x i - y i + y i = x i; grind
  cancel x y z h := by
    funext i
    have e : x i + z i = y i + z i := congrFun h i
    grind

@[simp] theorem add_apply (x y : Coef I) (i : I) : (x+y) i = x i + y i := rfl
@[simp] theorem sub_apply (x y : Coef I) (i : I) : (x-y) i = x i - y i := rfl
@[simp] theorem zero_apply (i : I) : (0 : Coef I) i = 0 := rfl

abbrev Base (A : Nat) (D L I : Type) := Table A D L (Coef I)
abbrev Column (L I : Type) := Col (Bool × L × Nat) I

variable (t : Base A D L I) (w : Word A)

def weighted : Table A (D × Rat) L (Coef I) where
  arity d := t.arity d.1
  allowed d := t.allowed d.1
  anchor d s l := times d.2 (t.anchor d.1 s l)
  entry d s l i := times d.2 (t.entry d.1 s l i)

def column (e : Expr (D × Rat)) : Column L I :=
  fun x => coeff (weighted t) w e x.1 x.2.1 x.2.2

def scale (a : Rat) : Expr (D × Rat) → Expr (D × Rat)
  | .atom d j => .atom (d.1,a*d.2) j
  | .add x y => .add (scale a x) (scale a y)
  | .sub x y => .sub (scale a x) (scale a y)

theorem legal_scale (a : Rat) (e : Expr (D × Rat)) (h : e.Legal (weighted t) r w) :
    (scale a e).Legal (weighted t) r w := by
  induction e with
  | atom _ _ => exact ⟨h.small,h.fits,h.strict,h.available⟩
  | add x y ix iy | sub x y ix iy => exact ⟨ix h.1,iy h.2⟩

theorem column_scale (a : Rat) (e : Expr (D × Rat)) :
    column t w (scale a e) = mul a (column t w e) := by
  funext q i
  simp only [column,coeff,mul,times]
  induction e with
  | atom d j =>
    simp only [scale,Expr.read,weighted]
    generalize t.arity d.1 = n
    induction n with
    | zero =>
      simp only [Expr.part,Expr.gate]
      split
      · simp only [times]; grind
      · change (0 : Rat) = a * 0; grind
    | succ n ih =>
      simp only [Expr.part,add_apply,Expr.gate,ih]
      split <;> simp only [times,zero_apply] <;> grind
  | add x y ix iy | sub x y ix iy =>
    simp only [scale,Expr.read,add_apply,sub_apply,ix,iy]
    grind

end EH26.Sweep.Pivot
