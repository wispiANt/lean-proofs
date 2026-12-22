module

public import EH26.Roles52

/-! One common field type for the table, the reference positions
and the active positions. The only division is by a positive reference. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Lead52
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49 Natural
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Lean.Grind.Preorder (lt_trans)
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {A B F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {deg : Nat} {P : Placed s l c v iv J deg}
  (D : Ready P) {n : Nat} (b : Fin n → B)

def refs := Profile50.tidy (l.new.map D.blocks.plan.ref)
def pool (x : Pick D b) := refs D ++ (roles l.back n).map x.site
def scene (x : Pick D b) := env P.N.r (List.ofFn D.a) (pool D b x)

theorem ordered (x : Pick D b) : Increasing (pool D b x) := by
  refine List.pairwise_append.mpr ⟨Profile50.tidy_inc _,List.pairwise_map.mpr x.inc,?_⟩
  intro i hi j hj
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp (Profile50.tidy_mem.mp hi)
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hj
  exact Lean.Grind.Preorder.lt_trans (Review49.front_ref D a).2
    (Lean.Grind.Preorder.lt_trans D.blocks.plan.reserve.lt (Lean.Grind.Preorder.lt_trans D.blocks.plan.ba (x.inside r).1))

theorem uniform : Trajectory.Uniform (scene D b) := by
  intro x y
  apply Seed48.table_same P.N.good D.unique _ _ (ordered D b x) (ordered D b y)
  simp only [pool,List.map_append,List.map_map,Function.comp_def,x.label,y.label]

theorem refAt (a : B) : ∃ k : Nat, ∀ x, (pool D b x)[k]? = some (D.blocks.plan.ref a) := by
  have m : D.blocks.plan.ref a ∈ refs D :=
    Profile50.tidy_mem.mpr (List.mem_map.mpr ⟨a,l.allB a,rfl⟩)
  obtain ⟨k,h⟩ := List.getElem?_of_mem m
  exact ⟨k,fun x => (List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).choose).trans h⟩

theorem siteAt (r : Fin n) : ∃ k : Nat, ∀ x, (pool D b x)[k]? = some (x.site r) := by
  obtain ⟨k,h⟩ := List.getElem?_of_mem (full l.back r)
  refine ⟨(refs D).length+k,fun x => ?_⟩
  simp [pool,List.getElem?_append_right,h]

theorem coord_graph (r : Fin n) (j : Fin (P.layout.dim (b r))) :
    Graph (scene D b) (fun x => U D b x r j) := by
  obtain ⟨k,h⟩ := refAt D b (b r)
  obtain ⟨t,g⟩ := siteAt D b r
  let a := P.layout.U (b r) k j
  let u := P.layout.U (b r) t j
  refine ⟨.equal (.mul a.up (.var 0 0 0)) u.up,fun x y => ?_⟩
  simp only [Sentence.holds,Term.eval,adj,Term.up_eval]
  change a.eval (ops P.N.F) (scene D b x) * y = u.eval (ops P.N.F) (scene D b x) ↔ _
  have ha : a.eval (ops P.N.F) (scene D b x) =
      divisors (data P.N.r) P.layout D.a D.blocks.plan.ref (b r) j :=
    P.layout.U_ok _ (data P.N.r) D.a P.N.r.goals _ _ _ (h x) j
  have hu : u.eval (ops P.N.F) (scene D b x) =
      applyMat (P.layout.readD (b r) D.a) (P.layout.vector (data P.N.r) (x.site r)) j :=
    P.layout.U_ok _ (data P.N.r) D.a P.N.r.goals _ _ _ (g x) j
  rw [ha,hu,U,divide_eval]
  have nz := Lean.Grind.Preorder.ne_of_gt (D.normalized.1 (b r) j)
  have m := Lean.Grind.Field.inv_mul_cancel nz
  have m' := Lean.Grind.Field.mul_inv_cancel nz
  constructor
  · intro e; rw [← e,← Lean.Grind.Semiring.mul_assoc,m,Lean.Grind.Semiring.one_mul]
  · intro e; rw [e,← Lean.Grind.Semiring.mul_assoc,m',Lean.Grind.Semiring.one_mul]

abbrev Code (P : Placed s l c v iv J deg) := Env (Coeff50.Entry P.layout) × Term

theorem coeff_graph (p : Code P) :
    Graph (scene D b) (fun _ => Option50.poly D p) := by
  obtain ⟨k,h⟩ := Classical.axiomOfChoice (refAt D b)
  let q : Env Term := fun d i j => (p.1 d i j).term (k (p.1 d i j).b)
  have ok (x : Pick D b) : Subst.Realizes q (scene D b x)
      (Coeff50.entries D.blocks.plan.ref p.1 P.N.r D.a) := by
    intro d i j
    let z := p.1 d i j
    change (z.term _).eval (ops P.N.F) (env (Seed48.world (data P.N.r) P.N.r.goals)
      (List.ofFn D.a) (pool D b x)) = _
    rw [Coeff50.Entry.term,Term.eval,Seed48.Layout.entry_ok,
      P.layout.U_ok _ _ _ _ _ _ _ (h z.b x)]
    rfl
  have e : (fun x => (Subst.term q p.2).eval (ops P.N.F) (scene D b x)) =
      (fun _ => Option50.poly D p) := funext fun x => Subst.eval (ok x) _
  rw [← e]
  exact Graph.term _ _

end EH26.Frame.Lead52
