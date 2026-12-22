module

public import EH26.Start61Bounded

@[expose] public section
set_option maxHeartbeats 2000000
noncomputable section
namespace EH26.Frame.Response62
open Std Trajectory Gap45 Min47 Cells Place49 Sweep49
open Cell48 hiding join
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Cert50 Linear Rank54 Dispatch55
open Valued.Indexed hiding Index Source
open Seed48 hiding dot join
open Seed48 (dot)
open scoped Classical
open Syntax60 Erdos838.Sweep
open Matrix54 (slot slot_ok)
open Initial54 (skipN matchQ existsTuple atSlots)
open Start61 (graph graph_iff factorTerm factor_ok graphFor graphFor_iff terms setup specs Good Valid Common Regular)
open Move55 (join joined skip_ok raised_ok Xterm extendZ sub allRows quotient positive small)
open Transition56 (sub_iff all_iff quotient_iff positive_iff small_iff)
variable {A B : Type} (C : Cert A B) {I : Type} (U : Ultra I)
local notation "K" => Scalar U
local notation "G" => Gamma U
local notation "ν" => valuation U
variable {wd : Nat}
def pointBody (init : Bool) (n : Nat) : Valued.Formula :=
  .both (.pure (graphFor C init)) (matchQ (terms C) n)

def pointTest (init : Bool) (n : Nat) :=
  existsTuple C.m (existsTuple C.k (pointBody C init n))

def takeOut :=
  raise (join (skipN C.l.width) (skipN C.d)) C.d

theorem takeOut_ok (ys : List K) (e : Env K) (z : Fin C.l.width → K) (ts : List K) (lt : ts.length = C.d)
    (hy : ys.length = C.d) :
    Subst.Realizes (takeOut C) (binders (binders (binders e ys) (List.ofFn z)) ts)
      (binders e ts) :=
  raised_ok ts lt (joined (skip_ok _ _ List.length_ofFn) (skip_ok _ ys hy))

def inMap :=
  raise (join (skipN C.m) (join (skipN C.d) (skipN C.l.width))) C.m
def outMap :=
  join (skipN C.m) (raise (takeOut C) C.m)

def safeBody (b : B) (off : Nat) :=
  allRows (C.layout.dim b) fun r => allRows (C.layout.dim b) fun j =>
    let x := Seed48.dot (fun k => Subst.term (outMap C) (slot (C.layout.D b r k)))
      (fun k => Subst.term (inMap C) (Term.mul (slot (C.layout.B b k j)) (factorTerm C b j)))
    quotient x (Subst.term (outMap C) (factorTerm C b r))
      (small (decide (r=j)) (off+r.val) (off+j.val))

def safeTest (b : B) (off : Nat) :=
  existsTuple C.m (existsTuple C.m
    (.both (.pure (Subst.apply (outMap C) (graph C)))
      (.both (.pure (Subst.apply (inMap C) (graph C))) (safeBody C b off))))

def rawMap : Env Term := fun a _ k =>
  let h := join (skipN C.m) (skipN C.d)
  if a = 0 then Subst.term (join h (join (skipN C.l.width) (skipN C.d))) (Xterm C.s k)
  else if k < C.l.width then Subst.term h (.var k 0 0) else .int 0

def colMap := raise (takeOut C) C.m

def raw (k : Fin C.n) :=
  Subst.term (rawMap C) (C.layout.terms k)

def num (b : B) (r : Fin (C.layout.dim b)) :=
  Seed48.dot (fun k => slot (C.layout.D b r k)) (raw C)

def colBody (b : B) (off : Nat) : Valued.Formula :=
  .both (.pure (every C.n fun k =>
    .equal (Seed48.dot (fun j => slot (C.layout.B b k j)) (num C b)) (raw C k)))
    (allRows (C.layout.dim b) fun r =>
      quotient (num C b r) (Subst.term (colMap C) (factorTerm C b r)) (positive (off+r.val)))

def colTest (b : B) (off : Nat) :=
  existsTuple C.m (.both (.pure (Subst.apply (colMap C) (graph C))) (colBody C b off))

def optionTest (b : B) (off : Nat) :=
  Valued.Formula.both (sub (takeOut C) (pointTest C false (off+C.layout.dim b)))
    (colTest C b off)

def ReadAt (e : Env K) (ys : List K) (t : Fin C.m → K) :=
  ∀ a : Fin C.m → K, (graph C).holds (ops K) (binders (binders e ys) (List.ofFn a)) ↔ a = t

variable (ys : List (Scalar U)) (len : ys.length = C.d)
  (z : Fin C.l.width → Scalar U) (ys' : List (Scalar U)) (len' : ys'.length = C.d)
  (u : Nat → Gamma U) (off : Nat)

section
variable (e : Env (Scalar U))
local notation "E" => binders (binders (binders e ys) (List.ofFn z)) ys'

include len in
theorem readAt_of_regular (reg : (specs C wd).regular e) (init : Bool)
    (mem : test (C.region init) e ys) (t : Fin C.m → K)
    (ht : ∀ i, test (C.matrix i) e (t i::ys)) :
    ReadAt C U e ys t := by
  obtain ⟨_,rep,names⟩ := reg.2 init
  intro a
  rw [graph_iff,funext_iff]
  apply forall_congr'
  intro i
  obtain ⟨x,hx⟩ := names ys ((rep.2.2 ys len).mpr mem) (C.matrix i)
    (List.mem_map.mpr ⟨i,by simp [List.finRange],rfl⟩)
  exact (hx _).trans (by rw [(hx _).mp (ht i)])

include len len' in
theorem safe_iff (b : B) (a : Col G (C.layout.dim b))
    (hu : ∀ r : Fin (C.layout.dim b), u (off+r.val) = a r)
    (t t' : Fin C.m → K) (hy : ReadAt C U e ys t) (hy' : ReadAt C U e ys' t')
    (nz : ∀ j, rowScale C U e t' b j ≠ 0) :
    (safeTest C b off).holds ν E u ↔
    Protects ν (EH26.Frame.compose (readMat C U e t' b) (writeMat C U e t b)) a := by
  have ho (t t' : Fin C.m → K) : Subst.Realizes (outMap C)
      (binders (binders E (List.ofFn t')) (List.ofFn t))
      (binders (binders e ys') (List.ofFn t')) :=
    joined (skip_ok _ _ List.length_ofFn) (raised_ok _ List.length_ofFn
      (takeOut_ok C U ys _ z ys' len' len))
  have hi (t t' : Fin C.m → K) : Subst.Realizes (inMap C)
      (binders (binders E (List.ofFn t')) (List.ofFn t))
      (binders (binders e ys) (List.ofFn t)) :=
    raised_ok _ List.length_ofFn (joined (skip_ok _ _ List.length_ofFn)
      (joined (skip_ok _ ys' len') (skip_ok _ _ List.length_ofFn)))
  unfold ReadAt at hy hy'
  simp only [safeTest,Forward56.existsTuple_iff,Valued.Formula.holds,Subst.holds (hi _ _),
    Subst.holds (ho _ _),hy',hy,
    exists_eq_left,exists_and_left]
  let env' := binders (binders E (List.ofFn t')) (List.ofFn t)
  rw [safeBody,Transition56.all_iff,Protects]
  apply forall_congr'
  intro r
  rw [Transition56.all_iff]
  apply forall_congr'
  intro j
  have po := ho t t'
  have pi := hi t t'
  have fo := factor_ok C U e ys' len' t' b r
  have fi := factor_ok C U e ys len t b j
  have hn : (Subst.term (outMap C) (factorTerm C b r)).eval (ops K) env' ≠ 0 := by
    rw [Subst.eval po,fo]; exact nz r
  dsimp only
  rw [quotient_iff ν _ _ _ _ _ hn,small_iff,hu,hu,Subst.eval po,fo,dot_ok]
  unfold env'; simp only [Subst.eval po,Subst.eval pi,Term.eval,slot_ok,fi]
  unfold error EH26.Frame.compose readMat divideRows
  simp only [Lean.Grind.Semiring.mul_assoc,total_factor]
  rfl

end

section
variable (tape : Tape (Scalar U))
local notation "e₀" => read [tape]
local notation "E" => binders (binders (binders e₀ ys) (List.ofFn z)) ys'

def vector (tape : Tape K) (z : Fin C.l.width → K) :
    Col K C.n :=
  fun k => (C.layout.terms k).eval (ops K) (Place49.row C.s (push (extendZ z) (tail tape)))

local notation "V₀" => vector C U tape z

variable (t : Fin C.m → Scalar U)
local notation "G₀" => binders E (List.ofFn t)

include len len' in
theorem raw_ok (k : Fin C.n) :
    (raw C k).eval (ops K) G₀ = V₀ k := by
  apply Subst.eval
  intro a j r
  have h := joined (skip_ok E (List.ofFn t) List.length_ofFn)
    (skip_ok _ ys' len')
  have g := joined h (joined (skip_ok _ _ List.length_ofFn) (skip_ok _ ys len))
  by_cases ha : a = 0
  · simp only [rawMap,ha,if_true,Subst.eval g,Place49.row,flat,Xterm]
    cases eq : (cells C.s)[r]? with
    | none => exact Subst.zero
    | some ab => cases ab; rfl
  simp only [rawMap,if_neg ha,Place49.row,Trajectory.push,extendZ]
  split
  · rename_i hr
    rw [Subst.eval h]
    exact slot_ok _ z ⟨r,hr⟩
  · exact Subst.zero

include len len' in
theorem num_ok (b : B) (r : Fin (C.layout.dim b)) :
    (num C b r).eval (ops K) G₀ = applyMat (C.layout.readD b t) V₀ r := by
  simp only [num,dot_ok,slot_ok,raw_ok C U ys len z ys' len' tape t]
  rfl

include len len' in
theorem col_iff (b : B) (a : Col G (C.layout.dim b))
    (hu : ∀ r : Fin (C.layout.dim b), u (off+r.val) = a r)
    (hy : ReadAt C U e₀ ys' t) (nz : ∀ j, rowScale C U e₀ t b j ≠ 0) :
    (colTest C b off).holds ν E u ↔
      applyMat (writeMat C U e₀ t b) (applyMat (readMat C U e₀ t b) V₀) = V₀ ∧
      (∀ r, 0 < applyMat (readMat C U e₀ t b) V₀ r) ∧
      EH26.Frame.values ν (applyMat (readMat C U e₀ t b) V₀) = a := by
  have h (q : Fin C.m → K) : Subst.Realizes (colMap C) (binders E (List.ofFn q))
      (binders (binders e₀ ys') (List.ofFn q)) :=
    raised_ok _ List.length_ofFn (takeOut_ok C U ys _ z ys' len' len)
  unfold ReadAt at hy
  rw [colTest,Forward56.existsTuple_iff]
  simp only [Valued.Formula.holds,Subst.holds (h _),hy,exists_eq_left]
  rw [colBody,Valued.Formula.holds,Valued.Formula.holds,every_ok,Transition56.all_iff,
    writeMat,readMat,Place49.recover _ nz]
  apply and_congr
  · simp only [Sentence.holds,dot_ok,slot_ok,num_ok C U ys len z ys' len' tape t,
      raw_ok C U ys len z ys' len' tape t,funext_iff]
    rfl
  rw [funext_iff,← forall_and]
  apply forall_congr'
  intro r
  have fo := factor_ok C U e₀ ys' len' t b r
  have hn : (Subst.term (colMap C) (factorTerm C b r)).eval (ops K) G₀ ≠ 0 := by
    rw [Subst.eval (h _),fo]; exact nz r
  rw [quotient_iff ν _ _ _ _ _ hn,positive_iff,hu,Subst.eval (h _),fo,
    num_ok C U ys len z ys' len' tape t,EH26.Frame.values,divide_eval]

include len len' in
/-- Simultaneously decode the option q record, the fixed span, exact
reconstruction and all positive coordinates at the same named matrix.
The slots may occur at any offset in an arbitrary group environment. -/
theorem option_iff (b : B) (a : Col G (C.layout.dim b))
    (hu : ∀ r : Fin (C.layout.dim b), u (off+r.val) = a r)
    (qs : List G) (size : qs.length = C.size)
    (hq : atSlots u (off+C.layout.dim b) qs)
    (reg : (specs C wd).regular e₀) (valid : Valid C U e₀)
    (base : Fin C.m → K) (common : Common C U e₀ base) :
    (optionTest C b off).holds ν E u ↔
    ∃ (t : Fin C.m → K) (β : Fin C.k → K),
      test (C.region false) e₀ ys' ∧ Good C U e₀ ys' t ∧
      (∀ j, Fiber.Eval (C.basis j) e₀ (β j)) ∧
      Start61.values C U e₀ ys' t β = qs ∧
      Matrix54Span.fixed C.layout b base V₀ ∧
      applyMat (writeMat C U e₀ t b) (applyMat (readMat C U e₀ t b) V₀) = V₀ ∧
      (∀ r, 0 < applyMat (readMat C U e₀ t b) V₀ r) ∧
      EH26.Frame.values ν (applyMat (readMat C U e₀ t b) V₀) = a := by
  let n := off + C.layout.dim b
  have slots (q : List G) (h : q.length = qs.length) : atSlots u n q ↔ q = qs := by
    constructor
    · intro k
      apply List.ext_getElem h
      intro j p r
      exact (k ⟨j,p⟩).trans (hq ⟨j,r⟩).symm
    rintro rfl
    exact hq
  have point : (pointTest C false n).holds ν (binders e₀ ys') u ↔
      ∃ (x : Fin C.m → K) (β : Fin C.k → K),
        test (C.region false) e₀ ys' ∧
        (∀ j, test (C.matrix j) e₀ (x j::ys')) ∧
        (∀ j, Fiber.Eval (C.basis j) e₀ (β j)) ∧
        Start61.values C U e₀ ys' x β = qs := by
    rw [pointTest,Forward56.existsTuple_iff]
    apply exists_congr
    intro x
    rw [Forward56.existsTuple_iff]
    apply exists_congr
    intro β
    change (pointBody C false n).holds ν (setup C U e₀ ys' x β) u ↔ _
    rw [pointBody,Valued.Formula.holds,Valued.Formula.holds,graphFor_iff C U false e₀ ys' len',
      Forward56.matchQ_iff,Start61.values_eq C U e₀ ys' len',slots]
    · simp only [and_assoc]
    simp [Start61.values,Cert.size,Forward56.valuesOf,size]
  rw [optionTest,Valued.Formula.holds,sub_iff ν (takeOut_ok C U ys e₀ z ys' len' len),point]
  constructor
  · rintro ⟨⟨x,β,cell,hx,hβ,hq'⟩,col⟩
    have hy := readAt_of_regular C U ys' len' e₀ reg false cell x hx
    have same (r : Fin C.m → K) (h : ∀ i, test (C.matrix i) e₀ (r i::ys')) : r = x :=
      (hy r).mp ((graph_iff C U e₀ ys' r).mpr h)
    obtain ⟨r,g⟩ := valid false ys' len' cell
    obtain rfl := same r g.1
    obtain ⟨q,hq'',eq⟩ := common false ys' len' cell
    have nz := fun j => Lean.Grind.Preorder.ne_of_gt ((g.2.1 b).2 j)
    have data := (col_iff C U ys len z ys' len' u off tape r b a hu hy nz).mp col
    refine ⟨r,β,cell,g,hβ,hq', (eq b V₀).mp ?_,data⟩
    rw [same q hq'',Matrix54Span.fixed,← Place49.recover _ nz]
    exact data.1
  rintro ⟨x,β,cell,g,hβ,hq',_,data⟩
  have hy := readAt_of_regular C U ys' len' e₀ reg false cell x g.1
  exact ⟨⟨x,β,cell,g.1,hβ,hq'⟩,
    (col_iff C U ys len z ys' len' u off tape x b a hu hy
      (fun j => Lean.Grind.Preorder.ne_of_gt ((g.2.1 b).2 j))).mpr data⟩

end

end EH26.Frame.Response62
