module

public import EH26.Initial54
public import EH26.Matrix54Core
public import EH26.Value55

/-! A pair test makes the common graphs independent of the lookup
on arbitrary proposed tapes. It also checks the finitely many reference
coordinates used by normalization, including possible padding reads. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Support56
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49 Natural
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Cert50 Linear Sweep51 Option50 Sweep50 Seed48
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {K : Type} [Lean.Grind.Field K] [LT K]

def project (i : Nat) : Env Term :=
  fun d j k => if j = 0 then .var d i k else .int 0

theorem projections (a b : Tape K) :
    Subst.Realizes (project 0) (read [a,b]) (read [a]) ∧
    Subst.Realizes (project 1) (read [a,b]) (read [b]) := by
  constructor <;> intro d j k <;> cases j <;>
    simp [project,Term.eval,Subst.zero,Trajectory.read]

def same (n : Nat) (p : Sentence) : Sentence :=
  let q := Subst.apply (raise (project 0) n) p
  let r := Subst.apply (raise (project 1) n) p
  Cell48.all n (.both (.neg (.both q (.neg r))) (.neg (.both r (.neg q))))

theorem same_iff (n : Nat) (p : Sentence) (a b : Tape K) :
    (same n p).holds (ops K) (read [a,b]) ↔
    ∀ ys : List K, ys.length = n → (test p (read [a]) ys ↔ test p (read [b]) ys) := by
  rw [same,Cell48.all_iff]
  apply forall_congr'
  intro ys
  apply forall_congr'
  intro len
  rw [← len]
  simp only [test,Sentence.holds,Subst.holds (raised (projections a b).1 ys),
    Subst.holds (raised (projections a b).2 ys)]
  grind

variable {A B F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {deg : Nat} {P : Placed s l c v iv J deg}
  {D : Ready P} (w : Witnesses D)

def refTerm (b : B) (j : Fin (width (.play s l) deg)) :=
  Subst.term (fun d _ k => .var 0 0 (w.auxiliary.ref b (decide (d ≠ 0)) k).choose)
    (P.layout.terms j)

theorem ref_ok (e : Env K) (b : B) (j : Fin (width (.play s l) deg)) :
    (refTerm w b j).eval (ops K) e = Matrix54.rawRef w b e j :=
  Subst.eval (e':=Matrix54.refEnv w b e) (fun _ _ _ => rfl) _

def pair : Sentence :=
  .both (same P.N.vs.length (w.auxiliary.cell true)) (.both
    (every P.m fun i => same (P.N.vs.length+1) (w.auxiliary.matrix i))
    (.both (Sentence.all (Profile50.coeffs D).attach fun b => same 1 (w.auxiliary.basis b))
      (Sentence.all l.new fun b => every (width (.play s l) deg) fun j =>
        .equal (Subst.term (project 0) (refTerm w b j))
          (Subst.term (project 1) (refTerm w b j)))))

structure Agree (e e' : Env K) : Prop where
  initial : ∀ ys : List K, ys.length = P.N.vs.length →
    (test (w.auxiliary.cell true) e ys ↔ test (w.auxiliary.cell true) e' ys)
  matrix : ∀ i ys, List.length ys = P.N.vs.length → ∀ z,
    (test (w.auxiliary.matrix i) e (z::ys) ↔ test (w.auxiliary.matrix i) e' (z::ys))
  basis : ∀ b z, Fiber.Eval (w.auxiliary.basis b) e z ↔ Fiber.Eval (w.auxiliary.basis b) e' z
  refEq : ∀ b, Matrix54.rawRef w b e = Matrix54.rawRef w b e'

theorem pair_iff (a b : Tape K) :
    (pair w).holds (ops K) (read [a,b]) ↔ Agree w (read [a]) (read [b]) := by
  simp only [pair,Sentence.holds,same_iff,every_ok,Sentence.all_iff,List.mem_attach,
    l.allB,true_implies,Subst.eval (projections a b).1,Subst.eval (projections a b).2,ref_ok]
  constructor
  · rintro ⟨h,m,u,t⟩
    exact ⟨h,fun i ys len z => m i (z::ys) (by simp [len]),
      fun i z => u i [z] rfl,fun i => funext (t i)⟩
  intro h
  refine ⟨h.initial,?_,?_,fun i => congrFun (h.refEq i)⟩
  · rintro i (_|⟨z,ys⟩) len
    · simp at len
    exact h.matrix i ys (by simpa using len) z
  rintro i (_|⟨z,ys⟩) len
  · contradiction
  have : ys = [] := by simpa using len
  subst ys
  exact h.basis i z

def source : Word53.Source B :=
  .neg (.block 1 (.neg (.atom () [1,0] (.pure (pair w)))))

variable [LE K] {G : Type} [Lean.Grind.IntModule G] [LE G] [LT G]

theorem source_iff_value (ν : Valuation K G) (paint : Index → B) (r : Index → Tape K)
    (a : Entries G) (xs : List Index) :
    Value55.holds ν (source w) paint r a xs ↔
      ∀ i j : Fin xs.length, Agree w (read [r (xs.get i)]) (read [r (xs.get j)]) := by
  simp only [Value55.holds,source,Valued.Indexed.Source.holds,Valued.Indexed.world,
    Valued.Indexed.stack,Value55.data,Valued.eval,Valued.Formula.holds,
    List.map_cons,List.map_nil,not_exists,Classical.not_not,pair_iff]
  exact ⟨fun h i j => h i (fun _ => j),fun h i ρ => h i (ρ 0)⟩

variable [LawfulOrderLT K] [IsLinearOrder K] [Lean.Grind.OrderedRing K]

theorem source_iff (paint : Index → B) (r : Index → Tape K)
    (a : Entries (Group K)) (xs : List Index) :
    Word53.holds (source w) paint r a xs ↔
      ∀ i j : Fin xs.length, Agree w (read [r (xs.get i)]) (read [r (xs.get j)]) :=
  source_iff_value w (Natural.value K) paint r a xs

theorem actual (i j : Index) : Agree w (read [w.lifted i]) (read [w.lifted j]) := by
  rw [Sweep53.physical_eq,Sweep53.physical_eq]
  let f := diagonal w.U
  let a := direction l.back i
  let b := direction l.back j
  obtain ⟨bs,h⟩ := Profile50.Auxiliary.cells D w.samples.positions f w.auxiliary w.ivK
  refine ⟨fun ys len => ((h true a).1.2.2 ys len).symm.trans ((h true b).1.2.2 ys len),
    ?_,fun u z => ((h true a).2.2.1 u z).trans ((h true b).2.2.1 u z).symm,?_⟩
  · intro u ys len z
    have eq (k : Index) := w.auxiliary.matrix_eq u f k _
      (Profile50.matches_physical D w.samples.positions f k _) ys len z
    exact (eq a).trans (eq b).symm
  intro u
  rw [Matrix54.rawRef_eq,Matrix54.rawRef_eq]

theorem holds (a : Entries (Group (w.U.Power P.N.F))) (xs : List Index) :
    Word53.holds (source w) (Profile50.colors D) w.lifted a xs :=
  (source_iff w _ _ _ _).mpr fun _ _ => actual w _ _

end EH26.Frame.Support56
