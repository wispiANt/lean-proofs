module

public import EH26.Cert50Step
public import EH26.Option50Read

/-! One concrete semantic scheme for all incoming blocks.
Use the same family of answer embeddings for the column, protection
and pivot requirements. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Scheme50
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49 Option50
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {A B F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {T : EndTest B} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {deg : Nat} {P : Placed s l c v iv J deg}

variable {K : Type} [Lean.Grind.Field K] [LT K] [LE K] [LawfulOrderLT K]
  [IsLinearOrder K] [Lean.Grind.OrderedRing K]

variable (D : Ready P) (f : Map P.N.F K)
open Cert50
variable (ivK : EH26.Sweep.Scalar.Field.Uni.P.IVT K) (S : Span50.Samples D)
  (ps : Polys P) (φ : Index → B → Map P.N.F K)

def Family := ∀ i b, l.prior b = l.prior (P.N.r.color i) → Shift D i b f (φ i b)

omit [LE K] [LawfulOrderLT K] [IsLinearOrder K] [Lean.Grind.OrderedRing K] in
theorem family (h : ∀ i b, l.prior b = l.prior (P.N.r.color i) →
    ∃ g, Shift D i b f g) : ∃ g, Family D f g := by
  classical
  have all (i : Index) (b : B) : ∃ g, l.prior b = l.prior (P.N.r.color i) → Shift D i b f g := by
    by_cases e : l.prior b = l.prior (P.N.r.color i)
    · obtain ⟨g,k⟩ := h i b e
      exact ⟨g,fun _ => k⟩
    exact ⟨f,fun m => False.elim (e m)⟩
  exact ⟨fun i b => (all i b).choose,fun i b => (all i b).choose_spec⟩

def scheme (readQ : List K → List (Natural.Group K)) :
    Scheme K A B (Natural.Group K) (Nat → K) (List K) where
  toChart := Chart50.chart D f ivK S
  color := P.N.r.color
  prior := l.prior
  cell := region D f
  readQ := readQ
  q := qValues D ps f
  u := localU D f
  optionQ i b := qValues D ps (φ i b)
  optionCol i b := optionU D (φ i b) i b

variable (readQ : List K → List (Natural.Group K)) (h : Family D f φ)
include h

theorem pivots (fixed : List (Nat × Nat)) (T : Tests) (back : Bool) :
    (scheme D f ivK S ps φ readQ).Pivots (Option50.lower D f S.positions fixed T back) := by
  intro us i fs vs j gs x y p q a
  exact Option50.pivots D ivK S.positions S.inside fixed T back ps (h i _ a) x y p q

theorem options
    (read : ∀ i b, l.prior b = l.prior (P.N.r.color i) →
      readQ (point P (φ i b)) = qValues D ps (φ i b)) (i : Index) :
    let G := scheme D f ivK S ps φ readQ
    ∃ z out, G.offered (Natural.value K) i z out ∧
      ∀ j, j < i → G.safe (Natural.value K) i (point P f) out j := by
  refine ⟨(rows P f).Z (D.blocks.plan.visit i),fun b => point P (φ i b),?_,?_⟩
  · intro b a
    have shift := h i b a
    obtain ⟨m,r,p,e⟩ := Chart50.offered D f ivK S shift
    refine ⟨m,read i b a,r,p,?_⟩
    exact congrArg (values (Natural.value K)) (e.trans
      (congrArg (applyMat (readD D (φ i b) b)) shift.pivot.symm))
  intro j ji b a
  have shift := h i b a
  let x : Option50.String D i (P.N.r.color j) :=
    ⟨_,past.visit D ji,D.blocks.plan.label j⟩
  have e : Chart50.read D f (point P f) = table D f :=
    funext fun t => Fiber.value (Option50.named D f ivK t)
  change Protects _ (EH26.Frame.compose
    (Chart50.forward D f (P.N.r.color j) (point P (φ i b)))
    (Chart50.inverse D f (P.N.r.color j) (point P f))) (localU D f j)
  rw [(Chart50.option D f ivK shift _).1]
  unfold Chart50.inverse
  rw [e]
  exact shift.protects ivK x

abbrev actual := scheme D f ivK S ps φ (Option50.readQ D f ps)

/-- Remaining local formula obligation. No universal incoming parameter
or pivot condition remains to be established by its caller. -/
def Local :=
  ∀ i hs, (∀ h ∈ hs, h < i) → List.length hs ≤ bound P.layout.dim l.new →
    Expressed D f i (fun y => (actual D f ivK S ps φ).Move (Natural.value K) i y hs)

theorem realized (loc : Local D f ivK S ps φ) : Realized D f (actual D f ivK S ps φ) := by
  refine ⟨rfl,fun _ _ m => Chart50.region_frame D f ivK m,
    Option50.start D f ps ivK,fun _ _ _ e => Option50.gamma D f ps e,?_,loc⟩
  exact options D f ivK S ps φ _ h (fun i b e => (h i b e).readQ_eq ivK ps)

theorem answered (loc : Local D f ivK S ps φ)
    (fixed : List (Nat × Nat)) (T : Tests) (back : Bool) :
    Answered (actual D f ivK S ps φ) (Natural.value K)
      (Option50.lower D f S.positions fixed T back) :=
  Realized.answered D f ivK _ (realized D f ivK S ps φ h loc)
    (pivots D f ivK S ps φ _ h fixed T back)

end EH26.Frame.Scheme50
