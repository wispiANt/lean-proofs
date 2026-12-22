module

public import EH26.ValuedLocal

/-! Replace all observed values by positions in one common list of
polynomials. The fixed suffix is the list of free group entries. -/

@[expose] public section
namespace EH26.Valued
open Std Lean.Grind EH26.Frame EH26.Frame.Linear
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field EH26.Sweep.Scalar.Field.Uni
open scoped Classical
variable {F G : Type} [Lean.Grind.Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F]
  [OrderedRing F] [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
  [OrderedAdd G] {v : Valuation F G}

variable {A : Type}

def slot (t : Term) : List Term → Nat
  | [] => 0
  | a::ts => if Tree.same t a then 0 else slot t ts + 1

def coordinate (xs : List G) (i : Nat) : G := xs[i]?.getD 0

def unit : Nat → Row
  | 0 => [1]
  | n+1 => 0 :: unit n

omit [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
theorem unit_dot (xs : List G) (i : Nat) : dot (unit i) xs = coordinate xs i := by
  induction i generalizing xs with
  | zero =>
    cases xs <;> simp [coordinate,unit,dot,IntModule.one_zsmul,AddCommMonoid.add_zero]
  | succ i ih =>
    cases xs <;> simp [coordinate,unit,dot,IntModule.zero_zsmul,AddCommMonoid.zero_add,ih]

omit [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
theorem suffix (xs ys : List G) (i : Nat) :
    coordinate (xs ++ ys) (xs.length+i) = coordinate ys i := by
  simp [coordinate,List.getElem?_append_right]

omit [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
theorem slot_eq (ts : List Term) (t : Term) (h : t ∈ ts) (a : Term → G) (ys : List G) :
    coordinate (ts.map a ++ ys) (slot t ts) = a t := by
  induction ts with
  | nil => contradiction
  | cons u ts ih =>
    rw [slot]
    by_cases eq : t = u
    · subst t
      rw [if_pos ((Tree.same_iff ..).mpr rfl)]
      rfl
    rw [if_neg (mt (Tree.same_iff ..).mp eq)]
    simpa only [coordinate,List.map_cons,List.cons_append,List.getElem?_cons_succ] using
      ih ((List.mem_cons.mp h).resolve_left eq)

def Lin.row (ts : List Term) : Lin → Row
  | .zero => []
  | .var i => unit (ts.length+i)
  | .val a => unit (slot a ts)
  | .plus a b => sum (row ts a) (row ts b)
  | .scale n a => times n (row ts a)

omit [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
theorem Lin.dot_row (v : Valuation F G) (e : Env F) (ys : List G)
    (ts : List Term) (a : Lin) (h : a.terms ⊆ ts) :
    dot (row ts a) (obs v e ts ++ ys) = a.eval v e (coordinate ys) := by
  induction a with
  | zero => rfl
  | var i =>
    have t : ts.length = (obs v e ts).length := by simp [obs]
    rw [row,unit_dot,t,suffix]; rfl
  | val a => rw [row,unit_dot]; exact slot_eq ts a (h (.head _)) _ ys
  | plus a b ha hb =>
    rw [row,dot_sum,ha (fun _ m => h (List.mem_append_left _ m)),
        hb (fun _ m => h (List.mem_append_right _ m)),eval]
  | scale n a ha => rw [row,dot_times,ha h,eval]

def Test.polys : Test A → List Term
  | .leaf _ => []
  | .ask t f => t :: ((f .neg).polys ++ (f .zero).polys ++ (f .pos).polys)
  | .lt a y n => a.terms ++ y.polys ++ n.polys

theorem Test.sub_ask (t : Term) (f : Sign → Test A) (s : Sign) :
    (f s).polys ⊆ (ask t f).polys := by
  intro a h
  cases s <;> simp_all [polys]

end EH26.Valued
