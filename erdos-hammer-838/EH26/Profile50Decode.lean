module

public import EH26.Profile50Context

/-! Collect the finite fixed coordinates actually used in the graphs
of the basis coefficients, the decoding table and the cells. The W
formulas are chosen before the extension and the new cell points. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Profile50
open Std Trajectory Gap45 Min47 Cells Place49 Sweep49 Cell48
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open EH25.SweepOnline (orient orient_map)
open Lean.Grind.Preorder (lt_trans)
open scoped Classical
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {A B F : Type} [Lean.Grind.Field F] [LT F] {s : Schedule A}
  {l : Round A B} {T : EndTest B} {c : Index → B} {v : Index → Tape F}

variable [DecidableEq B] [LE F] [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {iv : P.IVT F} {J : Window} {deg : Nat} {P : Placed s l c v iv J deg} (D : Ready P)


def coeffs := D.V.es.flatMap Move49.Expr.coeffs

def coeffName (c : {z // z ∈ coeffs D}) : Sentence := (D.V.defs c.val c.property).choose

def tableName (i : Fin P.m) :=
  Subst.apply (Subst.lift (freeRow P.N.vs.length)) (D.θ i)

def addresses :=
  used D.blocks.formula ++ (coeffs D).attach.flatMap (fun c => used (coeffName D c)) ++
    (List.finRange P.m).flatMap (fun i => used (tableName D i))

theorem readable_base (samples : List Index) (fixed : List (Nat × Nat)) :
    Readable D samples fixed none (fun _ => env P.N.r [] []) := by
  intro d i k m
  match d with
  | 3 => exact stored_base D samples fixed m
  | 0 | 1 | 2 | _+4 =>
    simp only [env,Data.rows,List.getElem?_nil,Option.getD_none]
    exact stored_zero D samples fixed

variable (samples : List Index) (fixed : List (Nat × Nat)) (u : addresses D ⊆ fixed)

include u in
theorem table_code (i : Fin P.m) :
    ∃ q : Sentence, ∀ {K : Type} [Lean.Grind.Field K] [LT K] (f : Map P.N.F K)
      (a : Index) (w : Env K), Matches D samples fixed none f a w →
      ∀ ys : List K, ys.length = P.N.vs.length → ∀ z : K,
        test q w (z::ys) ↔ Fiber.Eval (D.θ i) (env (transport f P.N.r []) ys []) z := by
  have m : used (tableName D i) ⊆ fixed := fun _ h => u (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨i,by simp [List.finRange],h⟩))
  obtain ⟨q,r⟩ := recode D samples fixed (readable_base D samples fixed)
    (tableName D i) m (P.N.vs.length+1)
  refine ⟨q,?_⟩
  intro K _ _ f a w m ys len z
  refine (r f a w m (z::ys) (by simp [len])).trans ?_
  rw [map_empty,tableName,← len]
  exact Subst.holds (Subst.extend_ok (freeRow_ok (transport f P.N.r []) [] ys)
    (fun (_ _ : Fin 1) => z)) _

include u in
theorem coeff_code (h : Profile (.play s l) T c v) (b : {z // z ∈ coeffs D}) :
    ∃ q : Sentence, ∀ {K : Type} [Lean.Grind.Field K] [LT K] [LE K] [LawfulOrderLT K]
      [IsLinearOrder K] [Lean.Grind.OrderedRing K], Field.Uni.P.IVT K → ∀ (f : Map P.N.F K)
      (a : Index) (w : Env K), Matches D samples fixed none f a w → Fiber.Unique q w (f.map b.val) := by
  have m : used (coeffName D b) ⊆ fixed := fun _ t => u (List.mem_append_left _
    (List.mem_append_right _ (List.mem_flatMap.mpr ⟨b,List.mem_attach _ b,t⟩)))
  obtain ⟨q,r⟩ := recode D samples fixed (readable_basis D samples fixed h) (coeffName D b) m 1
  refine ⟨q,?_⟩
  intro K _ _ _ _ _ _ ivK f a w m
  let e := ctx P.N.r D.V.s
  have orig : Fiber.Unique (coeffName D b) e b.val := (D.V.defs b.val b.property).choose_spec
  have t := (map_test P.N.iv ivK f e [b.val] (Fiber.uniqueTest (coeffName D b))).mpr
    ((Fiber.unique_ok _ _ _).mpr orig)
  have name : Fiber.Unique (coeffName D b) (f.env e) (f.map b.val) :=
    (Fiber.unique_ok _ _ _).mp t
  exact fun z => (r f a w m [z] rfl).trans (name z)

include u in
theorem cell_code (h : Profile (.play s l) T c v) (init : Bool) :
    ∃ q : Sentence, ∀ {K : Type} [Lean.Grind.Field K] [LT K] [LE K] [LawfulOrderLT K]
      [IsLinearOrder K] (f : Map P.N.F K) (a : Index) (w : Env K),
      Matches D samples fixed (some init) f a w → ∀ bs : List (Band K),
      Represents P.N.vs.length D.blocks.formula
        (f.env (ctx P.N.r (D.blocks.support (if init then none else some a)))) bs →
      Represents P.N.vs.length q w bs := by
  have m : used D.blocks.formula ⊆ fixed := fun _ t =>
    u (List.mem_append_left _ (List.mem_append_left _ t))
  obtain ⟨q,r⟩ := recode D samples fixed (readable_cell D samples fixed h init)
    D.blocks.formula m P.N.vs.length
  refine ⟨q,?_⟩
  intro K _ _ _ _ _ f a w m bs rep
  exact ⟨rep.1,rep.2.1,fun ys len => (rep.2.2 ys len).trans (r f a w m ys len).symm⟩

end EH26.Frame.Profile50
