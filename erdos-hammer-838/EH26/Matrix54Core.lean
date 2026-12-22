module

public import EH26.Matrix54Terms

/-! Require inverse identities before scaling and positive
divisors. Compute every requested sign on the scaled columns. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Matrix54
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49
open Seed48 hiding sign
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Natural Option50 Sweep50
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {A B F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {deg : Nat} {P : Placed s l c v iv J deg}
  {D : Ready P} (w : Witnesses D)
variable {K : Type} [Lean.Grind.Field K] [LT K]

def signed (u : Field.Sign) (p : Term) : Sentence :=
  match u with
  | .zero => .equal p (.int 0)
  | .neg => .less p (.int 0)
  | .pos => .less (.int 0) p

def invTest (L : Layout B n m) (b : B) := every (L.dim b) fun i => every (L.dim b) fun j =>
  .equal (dot (fun a => slot (L.D b i a)) (fun a => slot (L.B b a j)))
    (if i = j then .int 1 else .int 0)

omit [DecidableEq B] in
theorem inv_iff (L : Layout B n m) (b : B) (e : Env K) (t : Fin m → K) :
    (invTest L b).holds (ops K) (binders e (List.ofFn t)) ↔
      EH26.Frame.compose (L.readD b t) (L.readB b t) = delta K := by
  simp only [invTest,every_ok,Sentence.holds,dot_ok,slot_ok,funext_iff,
    EH26.Frame.compose,delta,Layout.readD,Layout.readB]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  split
  · rw [Term.eval]; exact iff_of_eq (congrArg _ Lean.Grind.Ring.intCast_one)
  · rw [Term.eval]; exact iff_of_eq (congrArg _ Subst.zero)

def someTuple (m : Nat) (p : Sentence) := Sentence.neg (Cell48.all m (.neg p))

theorem tuple_iff (m : Nat) (p : Sentence) (e : Env K) :
    (someTuple m p).holds (ops K) e ↔ ∃ t : Fin m → K, test p e (List.ofFn t) := by
  simp only [someTuple,Sentence.holds,Cell48.all_iff,test,Classical.not_forall,
    Classical.not_not]
  constructor
  · rintro ⟨xs,len,h⟩
    have eq : List.ofFn (fun i : Fin m => xs[i.val]?.getD 0) = xs := by
      apply List.ext_getElem <;> simp [len]
    exact ⟨_,by rw [eq]; exact h⟩
  rintro ⟨t,h⟩
  exact ⟨_,List.length_ofFn,h⟩

variable [LE K] [LawfulOrderLT K] [IsLinearOrder K] [Lean.Grind.OrderedRing K]

theorem signed_iff (u : Field.Sign) (p : Term) (e : Env K) :
    (signed u p).holds (ops K) e ↔ sign (p.eval (ops K) e) = u := by
  cases u <;> simp only [signed,Sentence.holds,Term.eval,Subst.zero,sign] <;>
    simp only [ops] <;> split <;> grind

def body (ps : Polys P) : Sentence :=
  .both (graph w) (.both
    (Sentence.all l.new fun b => .both (invTest P.layout b)
      (every (P.layout.dim b) fun j => .less (.int 0) (factorTerm w b j)))
    (Sentence.all ps fun p => signed (sign (poly D p)) (coeff w p)))

def Good (ps : Polys P) (e : Env K) (ys : List K) (t : Fin P.m → K) :=
  (∀ i, test (w.auxiliary.matrix i) e (t i::ys)) ∧
  (∀ b, EH26.Frame.compose (P.layout.readD b t) (P.layout.readB b t) = delta K ∧
    ∀ j, 0 < factor w e t b j) ∧
  ∀ p ∈ ps, sign (coefficient w e t p) = sign (poly D p)

theorem body_iff (ps : Polys P) (e : Env K) (ys : List K) (len : ys.length = P.N.vs.length)
    (t : Fin P.m → K) :
    test (body w ps) (binders e ys) (List.ofFn t) ↔ Good w ps e ys t := by
  simp only [test,body,Sentence.holds,graph_iff,Sentence.all_iff,inv_iff,every_ok,
    Term.eval,Subst.zero,factor_ok w e ys len,signed_iff,coeff_ok w e ys len,Good,
    l.allB,true_implies]
  rfl

theorem good_actual (ps : Polys P) (f : Map P.N.F K) (a : Index)
    (ys : List K) (len : ys.length = P.N.vs.length) {k : Option Index}
    (dec : D.Decoded f k ys) :
    Good w ps (Profile50.physical D w.samples.positions f a) ys (Chart50.read D f ys) := by
  let e := Profile50.physical D w.samples.positions f a
  refine ⟨(graph_iff w e ys _).mp (graph_actual w f a ys len dec),fun b => ⟨?_,?_⟩,?_⟩
  · obtain ⟨t,u,_,inv,_⟩ := dec
    rw [show Chart50.read D f ys = t from funext fun i => Fiber.value (u i)]
    exact inv b
  · obtain ⟨t,u,pos,_⟩ := Review49.Ready.normal_decoded D f k ys dec
    rw [show Chart50.read D f ys = t from funext fun i => Fiber.value (u i),factor,rawRef_eq]
    exact pos b
  intro p _
  rw [← coeff_ok w _ ys len,coeff_eq w f a ys len]
  obtain ⟨t,u,h⟩ := Coeff50.decoded D f k ys dec
  unfold readPoly
  rw [show Chart50.read D f ys = t from funext fun i => Fiber.value (u i)]
  exact (signed_iff (sign (poly D p)) p.2 _).mp
    ((h p.1 _).mp ((signed_iff (sign (poly D p)) p.2 _).mpr rfl))

end EH26.Frame.Matrix54
