module

public import EH26.Cert50
public import EH26.Option50Physical
public import EH26.Profile50
public import EH26.Scheme50

/-! Common raw samples, coherent auxiliary profile and one
extension realizing every compatible answer over the same placement. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Sweep50
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49 Option50
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {A B F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {T : EndTest B} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {deg : Nat} {P : Placed s l c v iv J deg}

variable {K : Type} [Lean.Grind.Field K] [LT K] [LE K] [LawfulOrderLT K]
  [IsLinearOrder K] [Lean.Grind.OrderedRing K]

structure OptionAt (D : Ready P) (i : Index) (b : B) (f φ : Map P.N.F K) : Prop where
  shift : Shift D i b f φ
  decoded : ∀ k, D.Decoded f k (point P φ)
  column :
    let z := P.layout.vector (rows P f) (D.blocks.plan.visit i)
    applyMat (writeC D φ b) (applyMat (readD D φ b) z) = z ∧
      ∀ j, 0 < applyMat (readD D φ b) z j
  safe : ∀ a (x : Option50.String D i a), Protects (Natural.value K) (change D f φ a)
    (values (Natural.value K) (coords D f a x.val))

theorem optionAt (ivK : EH26.Sweep.Scalar.Field.Uni.P.IVT K) {D : Ready P}
    {i : Index} {b : B} {f φ : Map P.N.F K} (h : Shift D i b f φ) : OptionAt D i b f φ := by
  obtain ⟨_,rep⟩ := D.cells ivK f
  exact ⟨h,fun k => (rep k).2.2.1 _ (h.inside ivK k (rep k).1),
    h.column ivK,fun _ x => h.protects ivK x⟩

structure Witnesses (D : Ready P) where
  samples : Span50.Samples D
  auxiliary : Profile50.Auxiliary D samples.positions
  U : Ultra (Diagrams P.N.F)
  ivK : EH26.Sweep.Scalar.Field.Uni.P.IVT (U.Power P.N.F)
  φ : Index → B → Map P.N.F (U.Power P.N.F)
  options : ∀ i b, l.prior b = l.prior (P.N.r.color i) →
    OptionAt D i b (diagonal U) (φ i b)

theorem witnesses (D : Ready P) (h : Profile (.play s l) T c v) : Nonempty (Witnesses D) := by
  obtain ⟨S⟩ := Span50.samples D
  obtain ⟨aux⟩ := Profile50.auxiliary D h S.positions S.inside
  obtain ⟨U,ivt,opts⟩ := Option50.realize D h
  obtain ⟨φ,hφ⟩ := Scheme50.family D (diagonal U) opts
  exact ⟨S,aux,U,ivt,φ,fun i b ok => optionAt ivt (hφ i b ok)⟩

namespace Witnesses
variable {D : Ready P} (w : Witnesses D)

theorem family : Scheme50.Family D (diagonal w.U) w.φ :=
  fun i b ok => (w.options i b ok).shift

theorem answered (ps : Polys P)
    (loc : Scheme50.Local D (diagonal w.U) w.ivK w.samples ps w.φ)
    (tests : Cert50.Tests) (a : Cert50.Entries (Natural.Group (w.U.Power P.N.F))) :
    let G := Scheme50.actual D (diagonal w.U) w.ivK w.samples ps w.φ
    Cert50.Answered G (Natural.value (w.U.Power P.N.F))
      (Cert50.lower G l.back tests
        (Cert50.copyTape (diagonal w.U) ∘ Profile50.tape D (Profile50.codes D w.samples.positions)) a) := by
  unfold Profile50.codes
  dsimp only
  rw [Option50.lower_eq]
  exact Scheme50.answered D _ _ _ _ _ w.family loc _ _ _


open Cert50

def lifted := copyTape (diagonal w.U) ∘ Profile50.tape D (Profile50.codes D w.samples.positions)

theorem profile : Profile
    (.play s (Profile50.det l (Profile50.codes D w.samples.positions).length))
    (fun _ _ => False) (l.prior ∘ Profile50.colors D) w.lifted := by
  have init : Complete
      (.play s (Profile50.det l (Profile50.codes D w.samples.positions).length))
      l.prior P.N.iv [] (Profile50.colors D) (Profile50.tape D (Profile50.codes D w.samples.positions))
      ⟨[],fun _ => []⟩ (.check (fun _ => True) (fun _ _ => True)) :=
    ⟨w.auxiliary.dense,w.auxiliary.coherent,fun _ _ _ _ => ⟨trivial,trivial⟩⟩
  exact (init.extend (diagonal w.U) P.N.iv w.ivK).profile

theorem selectors (ps : Polys P) (tests : Tests)
    (old : Entries (Natural.Group (w.U.Power P.N.F))) {n : Nat}
    (size : ∀ x, (old.site x).length = n) :
    let G := Scheme50.actual D (diagonal w.U) w.ivK w.samples ps w.φ
    ∃ L, Addresses G l.back tests w.lifted (G.store l.back old) L := by
  intro G
  have len (i : Index) (b : B) : (G.optionQ i b).length = G.q.length := by
    change (qValues D ps (w.φ i b)).length = (qValues D ps (diagonal w.U)).length
    simp [qValues]
  exact Cert50.selectors tests G l.back old w.ivK size len w.auxiliary.dense w.profile

end Witnesses

end EH26.Frame.Sweep50
