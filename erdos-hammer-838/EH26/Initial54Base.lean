module

public import EH26.Sweep53Actual
public import EH26.Word53

/-! Read the auxiliary names of the constants occurring in the
basis polynomials. Match a list of terms to consecutive group slots. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Initial54
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49 Natural
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Cert50 Linear Sweep51 Option50 Sweep50
open scoped Classical
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {A B F : Type} [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]

def matchQ : List Term → Nat → Valued.Formula
  | [],_ => .pure (.truth true)
  | t::ts,n => .both (.both (.neg (.cmp (.val t) (.var n)))
      (.neg (.cmp (.var n) (.val t)))) (matchQ ts (n+1))

def valuesOf (e : Env F) (ts : List Term) := ts.map (fun t => val (t.eval (ops F) e))

def atSlots {G : Type} (u : Nat → G) (n : Nat) (qs : List G) :=
  ∀ i : Fin qs.length, qs.get i = u (n+i.val)

theorem matchQ_iff (e : Env F) (u : Nat → Group F) (ts : List Term) (n : Nat) :
    (matchQ ts n).holds (Natural.value F) e u ↔ atSlots u n (valuesOf e ts) := by
  induction ts generalizing n with
  | nil => simp [matchQ,Valued.Formula.holds,Sentence.holds,atSlots,valuesOf]; exact fun i => Fin.elim0 i
  | cons t ts ih =>
    simp only [matchQ,Valued.Formula.holds,Valued.Lin.eval,Local51.natural_lookup,ih]
    constructor
    · rintro ⟨⟨h,k⟩,g⟩ ⟨i,m⟩
      cases i with
      | zero => change val (t.eval (ops F) e) = u n; grind
      | succ i =>
        have r := g ⟨i,by simpa [valuesOf] using m⟩
        simp only [show n+1+i=n+(i+1) by omega] at r
        exact r
    intro h
    have z : val (t.eval (ops F) e) = u n := h ⟨0,by simp [valuesOf]⟩
    refine ⟨by rw [z]; simp [Lean.Grind.Preorder.lt_irrefl],?_⟩
    rintro ⟨i,m⟩
    rw [show n+1+i=n+(i+1) by omega]
    exact h ⟨i+1,by simpa [valuesOf] using m⟩

theorem stored (pre qs post : List (Group F)) :
    atSlots (Valued.coordinate (pre ++ qs ++ post)) pre.length qs := by
  rintro ⟨i,m⟩
  simp [Valued.coordinate,List.append_assoc,List.getElem?_append_right
    (Nat.le_add_right pre.length i),List.getElem?_append_left m,List.getElem?_eq_getElem m]

def selectName (depth pos : Nat) : Env Term
  | 0,i,j => if i = 0 ∧ j = 0 then .var pos 0 0 else .int 0
  | d+1,i,j => .var (depth+d) i j

private theorem getAt {X : Type} [BEq X] [LawfulBEq X] {xs : List X} {x : X} (m : x ∈ xs) :
    xs[xs.idxOf x]'(List.idxOf_lt_length_of_mem m) = x := by
  induction xs with
  | nil => contradiction
  | cons y xs ih =>
    by_cases h : y = x
    · subst y; simp
    have t := (List.mem_cons.mp m).resolve_left (Ne.symm h)
    simpa [List.idxOf_cons,show (y == x) = false by simpa using h] using ih t

def expr (cs : List F) (m d : Nat) : Move49.Expr F → Term
  | .coeff c => .var (cs.idxOf c) 0 0
  | .coord i => if i < d then .var (cs.length+(m+i)) 0 0 else .int 0
  | .add x y => .add (expr cs m d x) (expr cs m d y)
  | .mul x y => .mul (expr cs m d x) (expr cs m d y)

variable {K : Type} [Lean.Grind.Field K] [LT K]

omit [LE F] [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F] in
theorem expr_ok (f : Map F K) (cs : List F) (e : Env K) (ys ts : List K)
    (x : Move49.Expr F) (ok : ∀ c ∈ x.coeffs, c ∈ cs) :
    (expr cs ts.length ys.length x).eval (ops K)
      (binders (binders (binders e ys) ts) (cs.map f.map)) = x.evalOver f ys := by
  induction x with
  | coeff c =>
    have h := ok c (.head _)
    have k := List.idxOf_lt_length_of_mem h
    rw [expr,Term.eval,coord _ _ _ (by simpa using k),List.getElem?_map,
      List.getElem?_eq_getElem k,getAt h]
    rfl
  | coord i =>
    rw [expr,Move49.Expr.evalOver]
    split
    · rename_i m
      have k := shifted (binders (binders e ys) ts) (cs.map f.map) (ts.length+i) 0 0
      rw [List.length_map] at k
      exact k.trans ((shifted (binders e ys) ts i 0 0).trans (coord _ _ _ m))
    rename_i m
    simp [Term.eval,Subst.zero,List.getElem?_eq_none (Nat.le_of_not_gt m)]
  | add _ _ u v | mul _ _ u v =>
    rw [expr,Term.eval,Move49.Expr.evalOver,u (fun _ m => ok _ (List.mem_append_left _ m)),
      v (fun _ m => ok _ (List.mem_append_right _ m))]
    rfl

end EH26.Frame.Initial54
