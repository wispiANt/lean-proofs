module

public import EH26.ValuedCuts

/-! Eliminate one group coordinate by recording the chosen strict or
weak endpoint at each comparison on the path to an accepting leaf. -/

@[expose] public section
namespace EH26.Valued
open Std Lean.Grind EH26.Frame EH26.Frame.Linear
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field EH26.Sweep.Scalar.Field.Uni
open scoped Classical
variable {F G : Type} [Lean.Grind.Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F]
  [OrderedRing F] [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
  [OrderedAdd G] {v : Valuation F G}

open Test

def cons (x : G) (u : Nat → G) : Nat → G
  | 0 => x
  | i+1 => u i

def splitLin : Lin → Int × Lin
  | .zero => (0,.zero)
  | .var 0 => (1,.zero)
  | .var (i+1) => (0,.var i)
  | .val a => (0,.val a)
  | .plus a b =>
    let (i,x) := splitLin a
    let (j,y) := splitLin b
    (i+j,x.plus y)
  | .scale n a =>
    let (i,x) := splitLin a
    (n*i,x.scale n)

variable (v : Valuation F G) (e : Env F) (u : Nat → G)

omit [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] [LT G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
theorem split_eq (x : G) (l : Lin) :
    l.eval v e (cons x u) = (splitLin l).1 • x + (splitLin l).2.eval v e u := by
  induction l with
  | zero | val => simp [splitLin,Lin.eval,IntModule.zero_zsmul,AddCommMonoid.zero_add]
  | var i =>
    cases i <;> simp [splitLin,Lin.eval,cons,IntModule.zero_zsmul,IntModule.one_zsmul,
      AddCommMonoid.zero_add,AddCommMonoid.add_zero]
  | plus a b ha hb =>
    simp only [splitLin,Lin.eval,ha,hb,IntModule.add_zsmul]
    simp only [AddCommMonoid.add_assoc,AddCommMonoid.add_left_comm]
  | scale n a ha => simp only [splitLin,Lin.eval,ha,IntModule.zsmul_add,IntModule.mul_zsmul]

abbrev Cont := List Bound → List Bound → Test Bool

def branch (l r : List Bound) (a b : Cont) : Int → Lin → Test Bool
  | .ofNat 0, y => .lt y (a l r) (b l r)
  | .ofNat (n+1), y =>
    either (a l (⟨n,.scale (-1) y,true⟩::r)) (b (⟨n,.scale (-1) y,false⟩::l) r)
  | .negSucc n, y => either (a (⟨n,y,true⟩::l) r) (b l (⟨n,y,false⟩::r))

def project (p : Test Bool) : Cont :=
  match p with
  | .leaf z => fun l r => if z then Bound.test l r else .leaf false
  | .ask a f => fun l r => .ask a fun s => project (f s) l r
  | .lt y a b => fun l r => branch l r (project a) (project b) (splitLin y).1 (splitLin y).2

variable (d : Divisible G) (nz : Nonzero G)

abbrev Feasible (l r : List Bound) (x : G) := Fits (Bound.atPoint d v e u) Bound.strict l r x

theorem positive_iff (n : Nat) (y : Lin) (s : Bool) (x : G) :
    ((n+1 : Nat) : Int) • x + y.eval v e u < 0 ↔
      x < Bound.atPoint d v e u ⟨n,.scale (-1) y,s⟩ := by
  have h := Bound.eq d v e u ⟨n,.scale (-1) y,s⟩
  simp only [Lin.eval,IntModule.neg_zsmul,IntModule.one_zsmul] at h
  rw [IntModule.zsmul_natCast_eq_nsmul,← scale_lt n (x:=x)]
  grind

theorem negative_iff (n : Nat) (y : Lin) (s : Bool) (x : G) :
    -((n+1 : Nat) : Int) • x + y.eval v e u < 0 ↔
      Bound.atPoint d v e u ⟨n,y,s⟩ < x := by
  have h := Bound.eq d v e u ⟨n,y,s⟩
  rw [IntModule.neg_zsmul,IntModule.zsmul_natCast_eq_nsmul,← scale_lt n (y:=x)]
  grind

omit [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
theorem fit_left (l r : List Bound) (p : Bound) (x : G) :
    Feasible v e u d (p::l) r x ↔ Feasible v e u d l r x ∧
      Rel p.strict (Bound.atPoint d v e u p) x := by
  simp only [Feasible,Fits,List.forall_mem_cons]
  grind

omit [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
theorem fit_right (l r : List Bound) (p : Bound) (x : G) :
    Feasible v e u d l (p::r) x ↔ Feasible v e u d l r x ∧
      Rel p.strict x (Bound.atPoint d v e u p) := by
  simp only [Feasible,Fits,List.forall_mem_cons]
  grind

theorem branch_iff (l r : List Bound) (a b : Cont) (A B : G → Prop)
    (ha : ∀ l r, run v e u (a l r) = true ↔ ∃ x, Feasible v e u d l r x ∧ A x)
    (hb : ∀ l r, run v e u (b l r) = true ↔ ∃ x, Feasible v e u d l r x ∧ B x)
    (i : Int) (y : Lin) :
    run v e u (branch l r a b i y) = true ↔
      ∃ x, Feasible v e u d l r x ∧ if i • x + y.eval v e u < 0 then A x else B x := by
  cases i with
  | ofNat n =>
    cases n with
    | zero =>
      change _ ↔ ∃ x, Feasible v e u d l r x ∧ if (0:Int) • x + _ < 0 then _ else _
      simp only [branch,run,IntModule.zero_zsmul,AddCommMonoid.zero_add]
      split <;> first | exact ha _ _ | exact hb _ _
    | succ n =>
      rw [branch,either_iff,ha,hb]
      simp only [fit_left,fit_right,Rel,ite_true,Bool.false_eq_true,ite_false,← Std.not_lt,
        ← positive_iff]
      grind
  | negSucc n =>
    rw [branch,either_iff,ha,hb]
    simp only [fit_left,fit_right,Rel,ite_true,Bool.false_eq_true,ite_false,← Std.not_lt,
      ← negative_iff]
    grind

include nz in
theorem project_iff (p : Test Bool) (l r : List Bound) :
    run v e u (project p l r) = true ↔
    ∃ x, Feasible v e u d l r x ∧ run v e (cons x u) p = true := by
  induction p generalizing l r with
  | leaf z => cases z <;> simp [project,run,Bound.test_iff d v e u nz,Feasible]
  | ask a f ih => exact ih _ _ _
  | lt y a b ha hb =>
    rw [project,branch_iff v e u d l r _ _ _ _ ha hb]
    apply exists_congr
    intro x
    rw [run,split_eq]
    split <;> rfl

def group (p : Test Bool) := project p [] []

include d nz in
theorem group_iff (p : Test Bool) :
    run v e u (group p) = true ↔ ∃ x, run v e (cons x u) p = true := by
  simp [group,project_iff v e u d nz,Feasible,Fits]

end EH26.Valued
