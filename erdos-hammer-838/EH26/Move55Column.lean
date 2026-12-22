module

public import EH26.Move55Safe

/-! Option column from the same Z, testing reconstruction and normalized coordinates. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Move55
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49 Natural
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Cert50 Linear Sweep51 Option50 Sweep50 Seed48
open scoped Classical
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {A B F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {deg : Nat} {P : Placed s l c v iv J deg}
  {D : Ready P} (w : Witnesses D)
variable {K : Type} [Lean.Grind.Field K] [LT K] [LE K]
  [LawfulOrderLT K] [IsLinearOrder K] [Lean.Grind.OrderedRing K]


open Initial54 Matrix54
local notation "ν" => Natural.value K
local notation "m" => P.m

def rawMap (P : Placed s l c v iv J deg) : Env Term := fun a _ k =>
  let h := join (skipN P.m) (skipN P.N.vs.length)
  if a = 0 then Subst.term (join h (join (skipN l.width) (skipN P.N.vs.length))) (Xterm s k)
  else if k < l.width then Subst.term h (.var k 0 0) else .int 0

def colMap (P : Placed s l c v iv J deg) := raise (takeOut P) P.m

def raw (P : Placed s l c v iv J deg) (k : Fin (width (.play s l) deg)) :=
  Subst.term (rawMap P) (P.layout.terms k)

def num (P : Placed s l c v iv J deg) (b : B) (r : Fin (P.layout.dim b)) :=
  dot (fun k => slot (P.layout.D b r k)) (raw P)

def colBody (b : B) (off : Nat) : Valued.Formula :=
  .both (.pure (every (width (.play s l) deg) fun k =>
    .equal (dot (fun j => slot (P.layout.B b k j)) (num P b)) (raw P k)))
    (allRows (P.layout.dim b) fun r =>
      quotient (num P b r) (Subst.term (colMap P) (factorTerm w b r)) (positive (off+r.val)))

def colTest (b : B) (off : Nat) :=
  existsTuple m (.both (.pure (Subst.apply (colMap P) (graph w))) (colBody w b off))

def optionTest (ps : Polys P) (b : B) (off : Nat) :=
  Valued.Formula.both (sub (takeOut P) (pointTest w ps false (off+P.layout.dim b)))
    (colTest w b off)

variable (f : Map P.N.F K) (i : Index) (ys : List K) (len : ys.length = P.N.vs.length)
  (z : Fin l.width → K) (ys' : List K) (len' : ys'.length = P.N.vs.length)
  (u : Nat → Group K) (off : Nat)
local notation "e₀" => Profile50.physical D w.samples.positions f i
local notation "E" => binders (binders (binders e₀ ys) (List.ofFn z)) ys'
local notation "T₀" => Chart50.read D f ys'
local notation "G₀" => binders E (List.ofFn T₀)
local notation "V₀" => Chart50.raw D f i (extendZ z)

include len len' in
omit [LE K] [LawfulOrderLT K] [IsLinearOrder K] [Lean.Grind.OrderedRing K] in
theorem raw_ok (k : Fin (width (.play s l) deg)) :
    (raw P k).eval (ops K) G₀ = V₀ k := by
  apply Subst.eval
  intro a j r
  have h := joined (skip_ok E (List.ofFn T₀) List.length_ofFn)
    (skip_ok _ ys' len')
  have g := joined h (joined (skip_ok _ _ List.length_ofFn) (skip_ok _ ys len))
  by_cases ha : a = 0
  · simp only [rawMap,ha,if_true,Subst.eval g,X_ok]
  simp only [rawMap,if_neg ha,extendZ]
  split
  · rename_i hr
    rw [Subst.eval h]
    exact slot_ok _ z ⟨r,hr⟩
  · exact Subst.zero

include len len' in
omit [LE K] [LawfulOrderLT K] [IsLinearOrder K] [Lean.Grind.OrderedRing K] in
theorem num_ok (b : B) (r : Fin (P.layout.dim b)) :
    (num P b r).eval (ops K) G₀ = applyMat (P.layout.readD b T₀) V₀ r := by
  simp only [num,dot_ok,slot_ok,raw_ok w f i ys len z ys' len']
  rfl

theorem span_ok (ivK : Field.Uni.P.IVT K) (b : B) (hy : Chart50.frame D f ys') :
    applyMat (P.layout.readB b T₀) (applyMat (P.layout.readD b T₀) V₀) = V₀ ↔
    Chart50.span D f w.samples b V₀ := by
  rw [Chart50.span_iff D f ivK _ hy,← Place49.recover _ (nonzero f ys' hy b)]
  refine ⟨fun h => ⟨_,h⟩,?_⟩
  rintro ⟨x,h⟩
  change applyMat (Chart50.inverse D f b ys') (applyMat (Chart50.forward D f b ys') V₀) = V₀
  rw [← h,apply_compose (Chart50.forward D f b ys'),Chart50.identity D f hy,
    show applyMat (delta K) x = x from funext (Det48.apply_delta x)]

include len len' in
theorem col_iff (ivK : Field.Uni.P.IVT K) (b : B) (a : Col (Group K) (P.layout.dim b))
    (hu : ∀ r : Fin (P.layout.dim b), u (off+r.val) = a r)
    (hy : Chart50.frame D f ys') :
    (colTest w b off).holds ν E u ↔
      Chart50.span D f w.samples b V₀ ∧
      (∀ r, 0 < applyMat (Chart50.forward D f b ys') V₀ r) ∧
      values ν (applyMat (Chart50.forward D f b ys') V₀) = a := by
  have h (t : Fin m → K) : Subst.Realizes (colMap P) (binders E (List.ofFn t))
      (binders (binders e₀ ys') (List.ofFn t)) :=
    raised_ok _ List.length_ofFn (takeOut_ok ys _ z ys' len' len)
  rw [colTest,existsTuple_iff]
  simp only [Valued.Formula.holds,Subst.holds (h _),graph_read w f i ys' len' hy,
    exists_eq_left]
  rw [colBody,Valued.Formula.holds,Valued.Formula.holds,every_ok,all_iff,
    ← span_ok w f i z ys' ivK b hy]
  apply and_congr
  · simp only [Sentence.holds,dot_ok,slot_ok,num_ok w f i ys len z ys' len',
      raw_ok w f i ys len z ys' len',funext_iff]
    rfl
  rw [funext_iff,← forall_and]
  apply forall_congr'
  intro r
  have fo := factor_read w f i ys' len' b r
  unfold named at fo
  have hn : (Subst.term (colMap P) (factorTerm w b r)).eval (ops K) G₀ ≠ 0 := by
    rw [Subst.eval (h _),fo]; exact nonzero f ys' hy b r
  rw [quotient_iff _ _ _ _ _ hn,positive_iff,hu,Subst.eval (h _),fo,
    num_ok w f i ys len z ys' len',values,Chart50.forward,divide_eval]
  rfl

end EH26.Frame.Move55
