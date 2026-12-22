module

public import EH26.Cert50Transfer
public import EH26.Coeff50
public import EH26.Option50String

/-! The chart uses a single raw span for every incoming point.
The answer argument supplies only Z. X stays fixed at the visit. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Chart50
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

def read (y : List K) (j : Fin P.m) :=
  Fiber.endpoint (D.θ j) (env (transport f P.N.r []) y [])

def forward (b : B) (y : List K) :=
  divideRows (divisors (rows P f) P.layout (read D f y) D.blocks.plan.ref b)
    (P.layout.readD b (read D f y))

def inverse (b : B) (y : List K) :=
  scaleCols (divisors (rows P f) P.layout (read D f y) D.blocks.plan.ref b)
    (P.layout.readB b (read D f y))

def raw (i : Index) (z : Nat → K) : Col K (width (.play s l) deg) :=
  fun j => (P.layout.terms j).eval (ops K)
    (fun a _ k => if a = 0 then (rows P f).X (D.blocks.plan.visit i) k else z k)

def frame (y : List K) := ∃ k, D.Decoded f k y

variable (ivK : EH26.Sweep.Scalar.Field.Uni.P.IVT K) (S : Span50.Samples D)

theorem identity {y : List K} (h : frame D f y) (b : B) :
    EH26.Frame.compose (forward D f b y) (inverse D f b y) = delta K := by
  obtain ⟨k,dec⟩ := h
  obtain ⟨a,n,_,w⟩ := Review49.Ready.normal_decoded D f k y dec
  have e : read D f y = a := funext fun j => Fiber.value (n j)
  unfold forward inverse
  rw [e]
  exact w.inverse b

def span (b : B) (x : Col K (width (.play s l) deg)) :=
  Det48.Span ((S.xs b).map (fun i => P.layout.vector (rows P f) i.val)) x

include ivK in
theorem span_iff {y : List K} (h : frame D f y) (b : B) (x : Col K (width (.play s l) deg)) :
    span D f S b x ↔ ∃ w, applyMat (inverse D f b y) w = x := by
  obtain ⟨k,dec⟩ := h
  obtain ⟨a,n,w⟩ := S.decoded f ivK k y dec
  have e : read D f y = a := funext fun j => Fiber.value (n j)
  unfold inverse
  rw [e]
  exact w b x

def chart : Cert50.Chart K B (Nat → K) (List K) where
  dim := P.layout.dim
  colors := l.new
  full := l.allB
  frame := frame D f
  inSpan i b z := span D f S b (raw D f i z)
  coords b y i z := applyMat (forward D f b y) (raw D f i z)
  change b y y' := EH26.Frame.compose (forward D f b y') (inverse D f b y)
  identity b y h r s := congrFun (congrFun (identity D f h b) r) s
  transforms i b z y y' h _ hz := by
    obtain ⟨w,eq⟩ := (span_iff D f ivK S h b _).mp hz
    have t := apply_compose (forward D f b y') (inverse D f b y)
      (applyMat (forward D f b y) (raw D f i z))
    have e : applyMat (forward D f b y) (raw D f i z) = w := by
      rw [← eq,apply_compose,identity D f h]
      exact funext (Det48.apply_delta w)
    rw [e,eq] at t
    rw [e]
    exact t

include ivK in
theorem option {i : Index} {b : B} {φ : Map P.N.F K} (h : Shift D i b f φ) (a : B) :
    forward D f a (point P φ) = readD D φ a ∧ inverse D f a (point P φ) = writeC D φ a := by
  have e : read D f (point P φ) = table D φ := funext fun j => Fiber.value (h.named ivK j)
  unfold forward inverse readD writeC
  rw [e,h.factors a]
  exact ⟨rfl,rfl⟩

include ivK in
theorem region_frame {k : Option Index} {y : List K} (h : Cert50.region D f k y) :
    frame D f y := by
  obtain ⟨_,rep⟩ := D.cells ivK f
  exact ⟨k,(rep k).2.2.1 y (((rep k).1.2.2 y h.1).mpr h.2)⟩

theorem offered {i : Index} {b : B} {φ : Map P.N.F K} (h : Shift D i b f φ) :
    let z := (rows P f).Z (D.blocks.plan.visit i)
    let y := point P φ
    let A := chart D f ivK S
    Cert50.region D f (some i) y ∧ A.inSpan i b z ∧
      (∀ j, 0 < A.coords b y i z j) ∧
      A.coords b y i z = applyMat (readD D φ b) (P.layout.vector (rows P f) (D.blocks.plan.visit i)) := by
  obtain ⟨_,rep⟩ := D.cells ivK f
  have mem := h.inside ivK (some i) (rep _).1
  have dec : frame D f (point P φ) := ⟨some i,(rep _).2.2.1 _ mem⟩
  have r := option D f ivK h b
  refine ⟨⟨List.length_map _,((rep _).1.2.2 _ (List.length_map _)).mp mem⟩,
    (span_iff D f ivK S dec b _).mpr ?_,?_,?_⟩
  · rw [r.2]
    exact ⟨_,(h.column ivK).1⟩
  · simp only [chart,r.1]
    exact (h.column ivK).2
  · simp only [chart,r.1]; rfl

end EH26.Frame.Chart50
