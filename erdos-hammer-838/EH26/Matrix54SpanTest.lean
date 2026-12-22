module

public import EH26.Matrix54

/-! Check equality of fixed spaces for two rectangular matrix pairs.
The ambient vector is universally quantified. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Matrix54Span
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49 Seed48
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Natural Option50 Sweep50
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {A B F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {deg : Nat} {P : Placed s l c v iv J deg}
  {D : Ready P} (w : Witnesses D)
variable {K : Type} [Lean.Grind.Field K] [LT K]
open Matrix54 Cert50

def fixed (L : Layout B n m) (b : B) (t : Fin m → K) (x : Col K n) :=
  applyMat (L.readB b t) (applyMat (L.readD b t) x) = x

def fixes (L : Layout B n m) (b : B) (t : Fin m → Term) :=
  every n fun i => .equal (dot (fun j => t (L.B b i j))
    (fun j => dot (fun k => t (L.D b j k)) slot)) (slot i)

omit [DecidableEq B] in
theorem fixes_iff (L : Layout B n m) (b : B) (t : Fin m → Term) (e : Env K)
    (x : Col K n) (u : Fin m → K)
    (h : ∀ i, (t i).eval (ops K) (binders e (List.ofFn x)) = u i) :
    (fixes L b t).holds (ops K) (binders e (List.ofFn x)) ↔ fixed L b u x := by
  simp only [fixes,every_ok,Sentence.holds,dot_ok,slot_ok,h,fixed,funext_iff]
  rfl

def equivTest (p q : Sentence) := Sentence.both (.neg (.both p (.neg q))) (.neg (.both q (.neg p)))

theorem equiv_iff (p q : Sentence) (e : Env K) :
    (equivTest p q).holds (ops K) e ↔ (p.holds (ops K) e ↔ q.holds (ops K) e) := by
  simp only [equivTest,Sentence.holds]
  simp only [not_and,Classical.not_not,iff_iff_implies_and_implies]

def compareTest (L : Layout B n m) (b : B) (d : Nat) :=
  Cell48.all n (equivTest (fixes L b (fun j => .var (n+j.val) 0 0))
    (fixes L b (fun j => .var (n+(m+(d+j.val))) 0 0)))

theorem allTuple (n : Nat) (p : Sentence) (e : Env K) :
    (Cell48.all n p).holds (ops K) e ↔ ∀ x : Col K n, test p e (List.ofFn x) := by
  rw [Cell48.all_iff]
  constructor
  · exact fun h x => h _ List.length_ofFn
  intro h xs len
  have eq : List.ofFn (fun i : Fin n => xs[i.val]?.getD 0) = xs := by
    apply List.ext_getElem <;> simp [len]
  rw [← eq]
  exact h _

theorem skip (e : Env K) (xs : List K) {n : Nat} (len : xs.length = n) (k : Nat) :
    binders e xs (n+k) 0 0 = e k 0 0 := by
  rw [← len]
  exact shifted e xs k 0 0

omit [DecidableEq B] in
theorem compare_iff (L : Layout B n m) (b : B) (d : Nat) (e : Env K)
    (z t : Fin m → K) (ys : List K) (len : ys.length = d) :
    (compareTest L b d).holds (ops K)
      (binders (binders (binders e (List.ofFn z)) ys) (List.ofFn t)) ↔
    ∀ x, fixed L b t x ↔ fixed L b z x := by
  rw [compareTest,allTuple]
  apply forall_congr'
  intro x
  rw [test,equiv_iff]
  apply iff_congr
  · apply fixes_iff
    intro i
    rw [Term.eval,skip _ _ List.length_ofFn]
    exact slot_ok _ _ _
  apply fixes_iff
  intro i
  rw [Term.eval,skip _ _ List.length_ofFn,skip _ _ List.length_ofFn,skip _ _ len]
  exact slot_ok _ _ _

def after (m d : Nat) (p : Sentence) :=
  Subst.apply (raise (fun k i j => .var (m+k) i j) d) p

theorem after_iff (p : Sentence) (e : Env K) (z : Fin m → K)
    (ys : List K) (len : ys.length = d) :
    test (after m d p) (binders e (List.ofFn z)) ys ↔ test p e ys := by
  rw [after,← len]
  apply Subst.holds
  apply raised
  simpa only [List.length_ofFn] using shifted e (List.ofFn z)

def blockTest : Sentence := Sentence.all [true,false] fun init =>
  Cell48.all P.N.vs.length (.neg (.both (after P.m P.N.vs.length (w.auxiliary.cell init))
    (.neg (someTuple P.m (.both (Subst.apply
       (raise (raise (fun k i j => .var (P.m+k) i j) P.N.vs.length) P.m) (graph w))
       (Sentence.all l.new fun b => compareTest P.layout b P.N.vs.length))))))

def Common (e : Env K) (z : Fin P.m → K) :=
  ∀ init ys, ys.length = P.N.vs.length → test (w.auxiliary.cell init) e ys →
    ∃ t : Fin P.m → K, (∀ i, test (w.auxiliary.matrix i) e (t i::ys)) ∧
      ∀ b x, fixed P.layout b t x ↔ fixed P.layout b z x

theorem block_iff (e : Env K) (z : Fin P.m → K) :
    (blockTest w).holds (ops K) (binders e (List.ofFn z)) ↔ Common w e z := by
  have sub (ys : List K) (len : ys.length = P.N.vs.length) (t : Fin P.m → K) :
      test (Subst.apply (raise (raise (fun k i j => .var (P.m+k) i j) P.N.vs.length)
        P.m) (graph w)) (binders (binders e (List.ofFn z)) ys) (List.ofFn t) ↔
      ∀ i, test (w.auxiliary.matrix i) e (t i::ys) := by
    refine Iff.trans (Subst.holds ?_ _) (graph_iff w e ys t)
    have a := raised (raised (shifted e (List.ofFn z)) ys) (List.ofFn t)
    simpa only [len,List.length_ofFn] using a
  rw [blockTest,Sentence.all_iff]
  have eq (init : Bool) : init ∈ [true,false] := by cases init <;> simp
  simp only [eq,true_implies,Cell48.all_iff]
  apply forall_congr'
  intro init
  apply forall_congr'
  intro ys
  apply forall_congr'
  intro len
  have h := after_iff (w.auxiliary.cell init) e z ys len
  unfold test at h
  simp only [test,Sentence.holds,h,tuple_iff]
  have a := sub ys len
  unfold test at a
  simp only [a,Sentence.all_iff,l.allB,true_implies,compare_iff _ _ _ e z _ ys len]
  simp only [not_and,Classical.not_not]

end EH26.Frame.Matrix54Span
