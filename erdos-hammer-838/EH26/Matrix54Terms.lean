module

public import EH26.Sweep53Actual
public import EH26.Word53

/-! One tuple names the matrix at the given point. Read the
reference vectors from the W packet and compute the normalized columns. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Matrix54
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

def slot {m : Nat} (i : Fin m) := Term.var i.val 0 0

theorem slot_ok {m : Nat} (e : Env K) (t : Fin m → K) (i : Fin m) :
    (slot i).eval (ops K) (binders e (List.ofFn t)) = t i := by
  have h := coord e (List.ofFn t) i.val (by simp)
  simpa [slot,Term.eval,i.isLt] using h

def graph : Sentence :=
  every P.m fun i => .ex 1 1 (.both (.equal (.var 0 0 0) (.var (i.val+1) 0 0))
    (Subst.apply (Subst.lift (fun d j k => .var (P.m+d) j k)) (w.auxiliary.matrix i)))

theorem graph_iff (e : Env K) (ys : List K) (t : Fin P.m → K) :
    (graph w).holds (ops K) (binders (binders e ys) (List.ofFn t)) ↔
      ∀ i, test (w.auxiliary.matrix i) e (t i::ys) := by
  rw [graph,every_ok]
  apply forall_congr'
  intro i
  rw [Fiber.one]
  let u := binders e ys
  let z := binders u (List.ofFn t)
  have h : Subst.Realizes (fun d j k => .var (P.m+d) j k) z u := by
    simpa only [List.length_ofFn] using shifted u (List.ofFn t)
  change (∃ x : K, x = (slot i).eval (ops K) z ∧
    Fiber.Eval (Subst.apply (Subst.lift _) (w.auxiliary.matrix i)) z x) ↔ _
  rw [show (slot i).eval (ops K) z = t i from slot_ok u t i,exists_eq_left]
  exact Subst.holds (Subst.extend_ok h (fun (_ _ : Fin 1) => t i)) _

def refEnv (b : B) (e : Env K) : Env K :=
  fun d _ k => e 0 0 (w.auxiliary.ref b (decide (d ≠ 0)) k).choose

def rawRef (b : B) (e : Env K) : Col K (width (.play s l) deg) :=
  fun j => (P.layout.terms j).eval (ops K) (refEnv w b e)

def factor (e : Env K) (t : Fin P.m → K) (b : B) :=
  applyMat (P.layout.readD b t) (rawRef w b e)

def referenceTerm (b : B) (j : Fin (width (.play s l) deg)) :=
  Subst.term (fun d _ k => .var (P.m+P.N.vs.length) 0
    (w.auxiliary.ref b (decide (d ≠ 0)) k).choose) (P.layout.terms j)

def factorTerm (b : B) (r : Fin (P.layout.dim b)) :=
  dot (fun j => slot (P.layout.D b r j)) (referenceTerm w b)

def entryTerm (u : Coeff50.Entry P.layout) :=
  Term.mul (slot (P.layout.B u.b u.i u.j)) (factorTerm w u.b u.j)

def coeff (p : Env (Coeff50.Entry P.layout) × Term) : Term :=
  Subst.term (fun d i j => entryTerm w (p.1 d i j)) p.2

def columns (e : Env K) (t : Fin P.m → K) (b : B) :=
  scaleCols (factor w e t b) (P.layout.readB b t)

def coefficient (e : Env K) (t : Fin P.m → K) (p : Env (Coeff50.Entry P.layout) × Term) :=
  p.2.eval (ops K) (fun d i j => let u := p.1 d i j; columns w e t u.b u.i u.j)

theorem factor_ok (e : Env K) (ys : List K) (len : ys.length = P.N.vs.length)
    (t : Fin P.m → K) (b : B) (r : Fin (P.layout.dim b)) :
    (factorTerm w b r).eval (ops K) (binders (binders e ys) (List.ofFn t)) = factor w e t b r := by
  have h (j) : (referenceTerm w b j).eval (ops K)
      (binders (binders e ys) (List.ofFn t)) = rawRef w b e j := by
    apply Subst.eval
    intro d i k
    have p := shifted (binders e ys) (List.ofFn t) ys.length 0
      (w.auxiliary.ref b (decide (d ≠ 0)) k).choose
    rw [List.length_ofFn] at p
    rw [← len]
    exact p.trans (show binders e ys ys.length 0 _ = _ from by
      simpa only [Nat.add_zero,Term.eval] using! shifted e ys 0 0
        (w.auxiliary.ref b (decide (d ≠ 0)) k).choose)
  simp only [factorTerm,dot_ok,slot_ok,h]
  rfl

theorem coeff_ok (e : Env K) (ys : List K) (len : ys.length = P.N.vs.length)
    (t : Fin P.m → K) (p : Env (Coeff50.Entry P.layout) × Term) :
    (coeff w p).eval (ops K) (binders (binders e ys) (List.ofFn t)) = coefficient w e t p := by
  apply Subst.eval
  intro d i j
  dsimp only
  rw [entryTerm,Term.eval,slot_ok,factor_ok w e ys len]
  rfl

variable (f : Map P.N.F K) (a : Index) (ys : List K) (len : ys.length = P.N.vs.length)

theorem rawRef_eq (b : B) :
    rawRef w b (Profile50.physical D w.samples.positions f a) =
      P.layout.vector (rows P f) (D.blocks.plan.ref b) := by
  funext j
  apply congrArg (fun env => (P.layout.terms j).eval (ops K) env)
  funext d i k
  let h := w.auxiliary.ref b (decide (d ≠ 0)) k
  refine (Profile50.matches_physical D w.samples.positions f a none _ h.choose_spec.1).trans
    ((congrArg f.map (h.choose_spec.2 a)).trans ?_)
  by_cases z : d = 0 <;> simp only [Profile50.atRow,z,decide_true,decide_false,
    if_true,if_false,ne_eq,not_true_eq_false,not_false_eq_true] <;> rfl

include len in
theorem coeff_eq (p : Env (Coeff50.Entry P.layout) × Term) :
    let e := Profile50.physical D w.samples.positions f a
    (coeff w p).eval (ops K) (binders (binders e ys) (List.ofFn (Chart50.read D f ys))) =
      Option50.readPoly D f ys p := by
  intro e
  rw [coeff_ok w e ys len]
  simp only [coefficient,columns,factor,e,rawRef_eq]
  rfl

include len in
theorem graph_actual {k : Option Index} (dec : D.Decoded f k ys) :
    let e := Profile50.physical D w.samples.positions f a
    (graph w).holds (ops K) (binders (binders e ys) (List.ofFn (Chart50.read D f ys))) := by
  intro e
  rw [graph_iff]
  intro i
  obtain ⟨t,u,_⟩ := dec
  exact (w.auxiliary.matrix_eq i f a e
    (Profile50.matches_physical D w.samples.positions f a _) ys len _).mpr
    ((u i _).mpr (Fiber.value (u i)))

end EH26.Frame.Matrix54
