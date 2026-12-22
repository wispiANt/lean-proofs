module

public import EH26.FrameSizes

/-! Integer rows give the signs of every rational combination
by clearing denominators. A linear type is the whole negative cone. -/

@[expose] public section
namespace EH26.Frame.Linear
open Lean.Grind Std
variable {G M : Type} [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
    [OrderedAdd G] [IntModule M] [LE M] [LT M] [LawfulOrderLT M] [IsLinearOrder M]
    [OrderedAdd M]

abbrev Row := List Int

def dot : Row → List G → G
  | [], _ => 0
  | _::_, [] => 0
  | i::p, x::xs => i • x + dot p xs

def sum : Row → Row → Row
  | [], q => q
  | i::p, [] => i::p
  | i::p, j::q => (i+j) :: sum p q

def times (n : Int) (p : Row) := p.map (n * ·)

def cone (xs : List G) := fun p => dot p xs < 0

section
omit [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G]

theorem empty (p : Row) : dot p ([] : List G) = 0 := by cases p <;> rfl

theorem dot_sum (p q : Row) (xs : List G) : dot (sum p q) xs = dot p xs + dot q xs := by
  induction p generalizing q xs with
  | nil => simp [sum,dot,AddCommMonoid.zero_add]
  | cons i p ih =>
    cases q with
    | nil => rw [sum,show dot [] xs = 0 by rfl,AddCommMonoid.add_zero]
    | cons j q =>
      cases xs with
      | nil => simp [empty,AddCommMonoid.zero_add]
      | cons x xs =>
        simp only [sum,dot,ih,IntModule.add_zsmul]
        grind

theorem dot_times (n : Int) (p : Row) (xs : List G) :
    dot (times n p) xs = n • dot p xs := by
  induction p generalizing xs with
  | nil => exact (IntModule.zsmul_zero _).symm
  | cons i p ih =>
    cases xs with
    | nil => simp [empty,IntModule.zsmul_zero]
    | cons x xs =>
      change (n*i) • x + dot (times n p) xs = n • (i • x + dot p xs)
      rw [IntModule.mul_zsmul,ih,IntModule.zsmul_add]

theorem dot_neg (p : Row) (xs : List G) : dot (times (-1) p) xs = -dot p xs := by
  rw [dot_times,IntModule.neg_zsmul,IntModule.one_zsmul]
end

theorem comparison {xs : List G} {ys : List M} (h : cone xs = cone ys) (p q : Row) :
    dot p xs < dot q xs ↔ dot p ys < dot q ys := by
  have e := Iff.of_eq (congrFun h (sum p (times (-1) q)))
  unfold cone at e
  rw [dot_sum,dot_sum,dot_neg,dot_neg] at e
  grind

def Divisible (G : Type) [IntModule G] : Prop :=
  ∀ n : Nat, ∀ x : G, ∃ y, (n+1) • y = x

abbrev Threshold := Nat × Row

noncomputable def root (d : Divisible G) (xs : List G) (p : Threshold) :=
  (d p.1 (dot p.2 xs)).choose

omit [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
theorem root_eq (d : Divisible G) (xs : List G) (p : Threshold) :
    (p.1+1) • root d xs p = dot p.2 xs :=
  (d p.1 (dot p.2 xs)).choose_spec

theorem scale_lt (n : Nat) {x y : G} : (n+1) • x < (n+1) • y ↔ x < y := by
  constructor
  · intro h
    rcases LinearOrder.trichotomy x y with lt | eq | gt
    · exact lt
    · subst y
      exact False.elim (Preorder.lt_irrefl _ h)
    exact False.elim (Preorder.not_ge_of_lt h
      (OrderedAdd.nsmul_le_nsmul (Preorder.le_of_lt gt)))
  · intro lt
    exact (OrderedAdd.nsmul_lt_nsmul_iff _ lt).mpr (by omega)

theorem root_order (d : Divisible G) (xs : List G) (p q : Threshold) :
    root d xs p < root d xs q ↔
    dot (times ((q.1+1 : Nat) : Int) p.2) xs < dot (times ((p.1+1 : Nat) : Int) q.2) xs := by
  rw [dot_times,dot_times,IntModule.zsmul_natCast_eq_nsmul,IntModule.zsmul_natCast_eq_nsmul,
    ← root_eq d xs p,← root_eq d xs q,← NatModule.mul_nsmul,Nat.mul_comm, NatModule.mul_nsmul,
    scale_lt,scale_lt]

theorem same_roots (d : Divisible G) (e : Divisible M) {xs : List G} {ys : List M}
    (h : cone xs = cone ys) (p q : Threshold) :
    root d xs p < root d xs q ↔ root e ys p < root e ys q := by
  rw [root_order,root_order]
  exact comparison h _ _

end EH26.Frame.Linear
