module

public import EH26.Syntax60

@[expose] public section
set_option maxHeartbeats 1000000
set_option Elab.async false
noncomputable section
set_option linter.unusedSectionVars false
namespace EH26.Frame.Start61
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49 Natural
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Cert50 Linear Sweep51 Option50 Sweep50 Rank54
open Seed48 hiding sign
open Valued.Indexed hiding Index Source
open Matrix54 Matrix54Span Initial54 Support56 AtlasVisit56
open scoped Classical
open Syntax60 Erdos838.Sweep
variable {A B : Type} (C : Cert A B) {I : Type} (U : Ultra I)
local notation "K" => Scalar U

def graph : Sentence :=
  every C.m fun i => .ex 1 1 (.both (.equal (.var 0 0 0) (.var (i.val+1) 0 0))
    (Subst.apply (Subst.lift (fun d j k => .var (C.m+d) j k)) (C.matrix i)))

theorem graph_iff (e : Env K) (ys : List K) (t : Fin C.m → K) :
    (graph C).holds (ops K) (binders (binders e ys) (List.ofFn t)) ↔
      ∀ i, test (C.matrix i) e (t i::ys) := by
  rw [graph,every_ok]
  apply forall_congr'
  intro i
  rw [Fiber.one]
  let u := binders e ys
  let z := binders u (List.ofFn t)
  have h : Subst.Realizes (fun d j k => .var (C.m+d) j k) z u := by
    simpa only [List.length_ofFn] using shifted u (List.ofFn t)
  change (∃ x : K, x = (slot i).eval (ops K) z ∧
    Fiber.Eval (Subst.apply (Subst.lift _) (C.matrix i)) z x) ↔ _
  rw [show (slot i).eval (ops K) z = t i from slot_ok u t i,exists_eq_left]
  exact Subst.holds (Subst.extend_ok h (fun (_ _ : Fin 1) => t i)) _

def refEnv (b : B) (e : Env K) : Env K :=
  fun d _ k => e 0 0 (C.ref b (decide (d ≠ 0)) k)

def rawRef (b : B) (e : Env K) : Col K C.n :=
  fun j => (C.layout.terms j).eval (ops K) (refEnv C U b e)

def referenceTerm (b : B) (j : Fin C.n) :=
  Subst.term (fun d _ k => .var (C.m+C.d) 0
    (C.ref b (decide (d ≠ 0)) k)) (C.layout.terms j)

def factorTerm (b : B) (r : Fin (C.layout.dim b)) :=
  Seed48.dot (fun j => slot (C.layout.D b r j)) (referenceTerm C b)

def entryTerm (u : Coeff50.Entry C.layout) :=
  Term.mul (slot (C.layout.B u.b u.i u.j)) (factorTerm C u.b u.j)

def coeff (p : Env (Coeff50.Entry C.layout) × Term) : Term :=
  Subst.term (fun d i j => entryTerm C (p.1 d i j)) p.2

theorem factor_ok (e : Env K) (ys : List K) (len : ys.length = C.d)
    (t : Fin C.m → K) (b : B) (r : Fin (C.layout.dim b)) :
    (factorTerm C b r).eval (ops K) (binders (binders e ys) (List.ofFn t)) = rowScale C U e t b r := by
  have h (j) : (referenceTerm C b j).eval (ops K)
      (binders (binders e ys) (List.ofFn t)) = rawRef C U b e j := by
    apply Subst.eval
    intro d i k
    have p := shifted (binders e ys) (List.ofFn t) ys.length 0
      (C.ref b (decide (d ≠ 0)) k)
    rw [List.length_ofFn] at p
    rw [← len]
    exact p.trans (show binders e ys ys.length 0 _ = _ from by
      simpa only [Nat.add_zero,Term.eval] using! shifted e ys 0 0
        (C.ref b (decide (d ≠ 0)) k))
  simp only [factorTerm,dot_ok,slot_ok,h]
  rfl

theorem coeff_ok (e : Env K) (ys : List K) (len : ys.length = C.d)
    (t : Fin C.m → K) (p : Env (Coeff50.Entry C.layout) × Term) :
    (coeff C p).eval (ops K) (binders (binders e ys) (List.ofFn t)) = evalPoly C U e t p := by
  apply Subst.eval
  intro d i j
  dsimp only
  rw [entryTerm,Term.eval,slot_ok,factor_ok C U e ys len]
  rfl

def body : Sentence :=
  .both (graph C) (.both
    (Sentence.all C.l.new fun b => .both (invTest C.layout b)
      (every (C.layout.dim b) fun j => .less (.int 0) (factorTerm C b j)))
    (Sentence.all C.polys fun p => signed (C.target p) (coeff C p)))

def Good (e : Env K) (ys : List K) (t : Fin C.m → K) :=
  (∀ i, test (C.matrix i) e (t i::ys)) ∧
  (∀ b, EH26.Frame.compose (C.layout.readD b t) (C.layout.readB b t) = delta K ∧
    ∀ j, 0 < rowScale C U e t b j) ∧
  ∀ p ∈ C.polys, sign (evalPoly C U e t p) = C.target p

theorem body_iff (e : Env K) (ys : List K) (len : ys.length = C.d)
    (t : Fin C.m → K) :
    test (body C) (binders e ys) (List.ofFn t) ↔ Good C U e ys t := by
  simp only [test,body,Sentence.holds,graph_iff,Sentence.all_iff,inv_iff,every_ok,
    Term.eval,Subst.zero,factor_ok C U e ys len,signed_iff,coeff_ok C U e ys len,Good,
    C.l.allB,true_implies]
  rfl

def site : Sentence :=
  Sentence.all [true,false] fun init => Cell48.all C.d
    (.neg (.both (C.region init) (.neg (someTuple C.m (body C)))))

def Valid (e : Env K) :=
  ∀ init ys, ys.length = C.d → test (C.region init) e ys →
    ∃ t, Good C U e ys t

theorem site_iff (e : Env K) :
    (site C).holds (ops K) e ↔ Valid C U e := by
  rw [site,Sentence.all_iff]
  constructor
  · intro h init ys len mem
    have k := (Cell48.all_iff _ _ e).mp (h init (by cases init <;> simp)) ys len
    obtain ⟨t,p⟩ := (Matrix54.tuple_iff C.m (body C) (binders e ys)).mp
      (Classical.byContradiction fun no => k ⟨mem,no⟩)
    exact ⟨t,(body_iff C U e ys len t).mp p⟩
  intro h init _
  apply (Cell48.all_iff _ _ e).mpr
  intro ys len bad
  obtain ⟨t,p⟩ := h init ys len bad.1
  exact bad.2 ((Matrix54.tuple_iff _ _ _).mpr ⟨t,(body_iff C U e ys len t).mpr p⟩)

def blockTest : Sentence := Sentence.all [true,false] fun init =>
  Cell48.all C.d (.neg (.both (after C.m C.d (C.region init))
    (.neg (someTuple C.m (.both (Subst.apply
       (raise (raise (fun k i j => .var (C.m+k) i j) C.d) C.m) (graph C))
       (Sentence.all C.l.new fun b => compareTest C.layout b C.d))))))

def Common (e : Env K) (z : Fin C.m → K) :=
  ∀ init ys, ys.length = C.d → test (C.region init) e ys →
    ∃ t : Fin C.m → K, (∀ i, test (C.matrix i) e (t i::ys)) ∧
      ∀ b x, fixed C.layout b t x ↔ fixed C.layout b z x

theorem block_iff (e : Env K) (z : Fin C.m → K) :
    (blockTest C).holds (ops K) (binders e (List.ofFn z)) ↔ Common C U e z := by
  have sub (ys : List K) (len : ys.length = C.d) (t : Fin C.m → K) :
      test (Subst.apply (raise (raise (fun k i j => .var (C.m+k) i j) C.d)
        C.m) (graph C)) (binders (binders e (List.ofFn z)) ys) (List.ofFn t) ↔
      ∀ i, test (C.matrix i) e (t i::ys) := by
    refine Iff.trans (Subst.holds ?_ _) (graph_iff C U e ys t)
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
  have h := after_iff (C.region init) e z ys len
  unfold test at h
  simp only [test,Sentence.holds,h,Matrix54.tuple_iff]
  have a := sub ys len
  unfold test at a
  simp only [a,Sentence.all_iff,C.l.allB,true_implies,compare_iff _ _ _ e z _ ys len]
  simp only [not_and,Classical.not_not]



def specs (width : Nat) : Sweep53.Specs where
  width := width
  dimension := C.d
  basis := (List.finRange C.k).map C.basis
  matrix := (List.finRange C.m).map C.matrix
  cell := C.region

theorem frame_of_cell {e : Env K} {base : Fin C.m → K} {width : Nat}
    (reg : (specs C width).regular e) (valid : Valid C U e)
    (common : Common C U e base) (init : Bool) {ys : List K} (len : ys.length = C.d)
    (cell : test (C.region init) e ys) {t : Fin C.m → K}
    (named : ∀ i, test (C.matrix i) e (t i::ys)) :
    frameAt C U base e ys t := by
  obtain ⟨_,rep,names⟩ := reg.2 init
  have unique (u : Fin C.m → K) (h : ∀ i, test (C.matrix i) e (u i::ys)) : u = t := by
    funext i
    obtain ⟨x,hx⟩ := names ys ((rep.2.2 ys len).mpr cell) (C.matrix i)
      (List.mem_map.mpr ⟨i,by simp [List.finRange],rfl⟩)
    exact ((hx _).mp (h i)).trans ((hx _).mp (named i)).symm
  obtain ⟨u,g⟩ := valid init ys len cell
  obtain ⟨z,h,span⟩ := common init ys len cell
  rw [unique u g.1] at g
  rw [unique z h] at span
  refine ⟨len,g,fun b x => ?_⟩
  have nz := fun j => Lean.Grind.Preorder.ne_of_gt ((g.2.1 b).2 j)
  rw [← span b x,Matrix54Span.fixed,← Place49.recover (rowScale C U e t b) nz]
  constructor
  · exact fun r => ⟨_,r⟩
  rintro ⟨a,rfl⟩
  unfold writeMat
  rw [apply_compose (divideRows _ _),Place49.inverse _ nz _ _ (g.2.1 b).1]
  exact congrArg (applyMat (writeMat C U e t b)) (funext (Det48.apply_delta a))

end EH26.Frame.Start61
