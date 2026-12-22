module

public import EH26.Profile50Decode
public import EH26.ValuedProfile

/-! Assemble the deterministic auxiliary profile on the minimized
model. Its graphs read W only. A site is indexed in traversal order and
stored at its physical address in the coherent trajectory. -/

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

variable (samples : List Index)

def codes := packet D samples (addresses D)

structure Auxiliary where
  dense : Index.painted (colors D)
  coherent : Profile (.play s (det l (codes D samples).length)) (fun _ _ => False)
    (l.prior ∘ colors D) (tape D (codes D samples))
  sample : ∀ i ∈ samples, ∀ z k, Stored D samples (addresses D) none (fun _ => atRow (P:=P) i z k)
  ref : ∀ b z k, Stored D samples (addresses D) none
    (fun _ => atRow (P:=P) (D.blocks.plan.ref b) z k)
  matrix : Fin P.m → Sentence
  basis : {z // z ∈ coeffs D} → Sentence
  cell : Bool → Sentence
  matrix_eq : ∀ i, ∀ {K : Type} [Lean.Grind.Field K] [LT K] (f : Map P.N.F K)
    (a : Index) (w : Env K), Matches D samples (addresses D) none f a w →
    ∀ ys : List K, ys.length = P.N.vs.length → ∀ z : K,
      test (matrix i) w (z::ys) ↔ Fiber.Eval (D.θ i) (env (transport f P.N.r []) ys []) z
  basis_eq : ∀ b, ∀ {K : Type} [Lean.Grind.Field K] [LT K] [LE K] [LawfulOrderLT K]
    [IsLinearOrder K] [Lean.Grind.OrderedRing K], Field.Uni.P.IVT K → ∀ (f : Map P.N.F K)
    (a : Index) (w : Env K), Matches D samples (addresses D) none f a w →
    Fiber.Unique (basis b) w (f.map b.val)
  cell_eq : ∀ init, ∀ {K : Type} [Lean.Grind.Field K] [LT K] [LE K] [LawfulOrderLT K]
    [IsLinearOrder K] (f : Map P.N.F K) (a : Index) (w : Env K),
    Matches D samples (addresses D) (some init) f a w → ∀ bs : List (Band K),
    Represents P.N.vs.length D.blocks.formula
      (f.env (ctx P.N.r (D.blocks.support (if init then none else some a)))) bs →
    Represents P.N.vs.length (cell init) w bs

theorem auxiliary (h : Profile (.play s l) T c v) (samples : List Index)
    (ok : ∀ i ∈ samples, D.blocks.plan.refs.In i) : Nonempty (Auxiliary D samples) := by
  obtain ⟨matrix,m⟩ := Classical.axiomOfChoice (table_code D samples (addresses D) (fun _ t => t))
  obtain ⟨basis,b⟩ := Classical.axiomOfChoice (coeff_code D samples (addresses D) (fun _ t => t) h)
  obtain ⟨cell,u⟩ := Classical.axiomOfChoice (cell_code D samples (addresses D) (fun _ t => t) h)
  exact ⟨painted D,profile D h samples ok (addresses D),
    fun _ t => stored_sample D samples (addresses D) h t,stored_ref D samples (addresses D) h,
    matrix,basis,cell,m,b,u⟩

variable {K : Type} [Lean.Grind.Field K] [LT K] (f : Map P.N.F K)

def physical (a : Index) :=
  f.env (read [tape D (codes D samples) (direction l.back a)])

theorem matches_physical (a : Index) (zone : Option Bool) :
    Matches D samples (addresses D) zone f a (physical D samples f a) := by
  intro k _
  simp only [physical,tape,Function.comp_apply,involution]
  rfl

variable [LE K] [LawfulOrderLT K] [IsLinearOrder K] [Lean.Grind.OrderedRing K]

/-- One family of bands represents the copied cell formulas on W at
every index, in every extension. Every point gives a uniquely named
matrix using only the common data of the same W tape. -/
theorem Auxiliary.cells (U : Auxiliary D samples) (ivK : Field.Uni.P.IVT K) :
    ∃ bs : Option Index → List (Band K), ∀ init : Bool, ∀ a : Index,
      let k := if init then none else some a
      let w := physical D samples f a
      Represents P.N.vs.length (U.cell init) w (bs k) ∧
      Inside (bs k) (P.N.vs.map f.map) ∧
      (∀ b, Fiber.Unique (U.basis b) w (f.map b.val)) ∧
      ∀ ys, Inside (bs k) ys → D.Decoded f k ys ∧
        ∃ t : Fin P.m → K, (∀ i z, test (U.matrix i) w (z::ys) ↔ z = t i) ∧
          TableType P.N (D.blocks.plan.block k) f D.a t := by
  obtain ⟨bs,h⟩ := D.cells ivK f
  refine ⟨bs,?_⟩
  intro init a k w
  obtain ⟨rep,inside,dec,_⟩ := h k
  refine ⟨U.cell_eq init f a w (matches_physical D samples f a _) _ rep,inside,
    fun b => U.basis_eq b ivK f a w (matches_physical D samples f a _),?_⟩
  intro ys mem
  have len := (inside_length mem).trans rep.1
  have d := dec ys mem
  refine ⟨d,?_⟩
  obtain ⟨t,n,u,_⟩ := d
  exact ⟨t,fun i z =>
    (U.matrix_eq i f a w (matches_physical D samples f a _) ys len z).trans (n i z),u⟩

end EH26.Frame.Profile50
