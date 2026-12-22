module

public import EH26.Direct59
public import EH26.Group58
public import EH26.Physical58
public import EH26.Pivot58Symbols
public import EH26.Search58
public import EH26.Terminal57Fixed

@[expose] public section
set_option maxHeartbeats 1000000
set_option Elab.async false
noncomputable section
set_option linter.unusedSectionVars false
namespace EH26.Frame.Syntax60
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49 Natural
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Cert50 Linear Sweep51 Option50 Sweep50 Rank54
open Seed48 hiding sign
open Valued.Indexed hiding Index Source
open Matrix54 Matrix54Span Initial54 Support56 AtlasVisit56
open scoped Classical

open Erdos838.Sweep

/-- Data read by one forward pass. The schedule and round supply the
row interpretation, legal colours and visit order. -/
structure Cert (A B : Type) where
  s : Schedule A
  l : Round A B
  n : Nat
  m : Nat
  d : Nat
  k : Nat
  layout : Layout B n m
  ref : B → Bool → Nat → Nat
  matrix : Fin m → Sentence
  basis : Fin k → Sentence
  region : Bool → Sentence
  terms : List Term
  polys : List (Env (Coeff50.Entry layout) × Term)
  target : (Env (Coeff50.Entry layout) × Term) → Field.Sign
  program : Rank54.Program B
  priorTests : Tests
  slots : Slots B
  rules : Rules B
  recipe : Recipe B
  names : List B → List Term
  races : List B → List (List Dominance53.Race)

variable {A B : Type} (C : Cert A B) {I : Type} (U : Ultra I)
local notation "K" => Scalar U
local notation "V" => valuation U

def Cert.size := C.terms.length + C.polys.length
def Cert.tests := Word53.lower C.program
def Cert.offset := C.recipe.oldCommon + C.size + C.recipe.oldLocal
def Cert.widths (bs : List B) := (bs.map fun b => C.layout.dim b + C.size).sum
def Cert.alt (a b : B) :=
  C.offset + C.layout.dim a + C.widths (List.append_of_mem (C.l.allB b)).choose

abbrev State := (List K × (Fin C.m → K)) × (Fin C.k → K)
variable (base : Fin C.m → Scalar U) (tp : Nat → Tape (Scalar U))

def rowScale (e : Env K) (t : Fin C.m → K) (b : B) :=
  applyMat (C.layout.readD b t) (fun j => (C.layout.terms j).eval (ops K)
    (fun d _ k => e 0 0 (C.ref b (decide (d ≠ 0)) k)))

def writeMat (e : Env K) (t : Fin C.m → K) (b : B) :=
  scaleCols (rowScale C U e t b) (C.layout.readB b t)

def readMat (e : Env K) (t : Fin C.m → K) (b : B) :=
  divideRows (rowScale C U e t b) (C.layout.readD b t)

def evalPoly (e : Env K) (t : Fin C.m → K) (p : Env (Coeff50.Entry C.layout) × Term) :=
  p.2.eval (ops K) (fun d i j => let u := p.1 d i j; writeMat C U e t u.b u.i u.j)

def frameAt (e : Env K) (ys : List K) (t : Fin C.m → K) : Prop :=
  ys.length = C.d ∧
  ((∀ i, test (C.matrix i) e (t i::ys)) ∧
   (∀ b, EH26.Frame.compose (C.layout.readD b t) (C.layout.readB b t) = delta K ∧
     ∀ j, 0 < rowScale C U e t b j) ∧
   ∀ p ∈ C.polys, Field.Uni.sign (evalPoly C U e t p) = C.target p) ∧
  ∀ (b : B) (x : Col K C.n), Matrix54Span.fixed C.layout b base x ↔ ∃ u : Col K (C.layout.dim b), applyMat (writeMat C U e t b) u = x

local notation "E" => read [tp 0]
theorem inverse (y : State C U) (fr : frameAt C U base E y.1.1 y.1.2) (b : B) :
    EH26.Frame.compose (readMat C U E y.1.2 b) (writeMat C U E y.1.2 b) = delta K :=
  Place49.inverse _ (fun j => Lean.Grind.Preorder.ne_of_gt ((fr.2.1.2.1 b).2 j))
    _ _ (fr.2.1.2.1 b).1

def matrices : Matrices K B (Fin C.l.width → K) (State C U) C.n where
  dim := C.layout.dim
  colors := C.l.new
  full := C.l.allB
  column i z := fun k => (C.layout.terms k).eval (ops K)
    (Place49.row C.s (push (Move55.extendZ z) (tail (tp i))))
  frame y := frameAt C U base E y.1.1 y.1.2
  span b x := Matrix54Span.fixed C.layout b base x
  read b y := readMat C U E y.1.2 b
  write b y := writeMat C U E y.1.2 b
  inverse b y h := Syntax60.inverse C U base tp y h b
  recover b y h x hx := by
    obtain ⟨u,rfl⟩ := (h.2.2 b x).mp hx
    rw [apply_compose (readMat C U E y.1.2 b),Syntax60.inverse C U base tp y h b]
    exact congrArg (applyMat (writeMat C U E y.1.2 b)) (funext (Det48.apply_delta u))

def board := (Syntax60.matrices C U base tp).atlas

def cell (n : Nat) (y : State C U) :=
  frameAt C U base E y.1.1 y.1.2 ∧
  test (C.region (decide (n = 0))) (read [tp (n-1)]) y.1.1 ∧
  ∀ j, Fiber.Eval (C.basis j) E (y.2 j)

def proposed (y : State C U) :=
  Forward56.valuesOf V (binders (binders (binders E y.1.1) (List.ofFn y.1.2))
    (List.ofFn y.2)) C.terms ++ C.polys.map (fun p => Valued.value V (evalPoly C U E y.1.2 p))

structure Input (C : Cert A B) (U : Ultra I) (M : Type) where
  xs : List Index
  nd : xs.Nodup
  pos : 0 < xs.length
  loc : Nat → Index
  rank : Index → Nat
  inv : ∀ i, i < xs.length → rank (loc i) = i
  rankPos : Nat → Nat
  order : ∀ i, i < xs.length → ∀ j, j < i → before C.l.back (rankPos j) (rankPos i)
  get : ∀ i, i < xs.length → ∃ h, xs.get ⟨rankPos i,h⟩ = loc i
  old : Nat → A
  tape : Index → Tape (Scalar U)
  entries : (Nat → B) → Entries M
  marks : (Nat → B) → Marks M
  goal : List (Visit (Fin C.l.width → Scalar U) B) → Prop

variable (M : Type) (p : Input C U M)
def tapes (i : Nat) := p.tape (p.loc i)
def seen := (parts p.xs).flatMap (Value55.actual V C.tests p.tape)
def packet {G : Type} (g : Entries G) (i : Nat) := g.common ++ g.site (p.loc i)
variable [Lean.Grind.IntModule M] [LT M]
def game : Game (Fin C.l.width → K) B B (State C U) (Gamma U) M (Row → Prop) where
  n := p.xs.length
  legal i b := C.l.prior b = p.old i
  goal := p.goal
  allowed i b := C.l.prior b = p.old i
  answer _ b := b
  extend _ b := b
  cell := Syntax60.cell C U base (tapes C U M p)
  signs f := (seen C U M p).map Prod.fst = (p.marks f).map Prod.fst
  older := Cert50.nonzero (seen C U M p)
  q y := proposed C U (tapes C U M p) y
  utype := cone
  model := cone
  lower f := Cert50.nonzero (p.marks f)
  common f := (p.entries f).common.drop C.recipe.oldCommon
  col f i := listAt (Valued.coordinate (packet C U M p (p.entries f) i))
    (C.offset) (C.layout.dim (f i))
  optionQ f i b := listAt (Valued.coordinate (packet C U M p (p.entries f) i))
    (C.alt (f i) b + C.layout.dim b) C.size
  optionCol f i b := listAt (Valued.coordinate (packet C U M p (p.entries f) i))
    (C.alt (f i) b) (C.layout.dim b)

local notation "gm" => game C U base M p
local notation "bd" => board C U base (tapes C U M p)
local notation "obs" => seen C U M p
local notation "dt" => Game.data (gm) (bd) V

theorem lengths (sizes : ∀ f, (p.entries f).common.length = C.recipe.oldCommon + C.size)
    (h f y) (ok : (dt).Ready h f y) :
    (gm).older.length = ((gm).lower f).length ∧
    ((dt).actual f y h).length = ((dt).predicted f h).length ∧
    ((gm).q y).length = ((gm).common f).length := by
  refine ⟨?_,?_,?_⟩
  · have sig : (obs).map Prod.fst = (p.marks f).map Prod.fst := ok.signs
    change (Cert50.nonzero (obs)).length = (Cert50.nonzero (p.marks f)).length
    rw [← Word53.count_ok,← Word53.count_ok,sig]
  · simp [Data.actual,Data.predicted,Game.data,game,board,matrices,Matrices.atlas,Atlas.u,List.length_flatMap,listAt]
  · simp [game,proposed,Cert.size,Forward56.valuesOf,sizes]


local notation "reportOf" => fun f : Nat → B =>
  Slate.report (Value55.template (f ∘ p.rank) p.xs (p.entries f) (p.marks f))

def Cert.check (r : Report B) :=
  ∀ cs, cs = r.colors → ∀ row ∈ C.races cs, ∀ race ∈ row, race.check r

def Allowed (f : Nat → B) := ∀ i, i < p.xs.length → C.l.prior (f i) = p.old i

/-- The six fields used by the sweep. Consistency of the program,
races and recipe with the matrix formulas is a separate obligation. -/
structure Family : Prop where
  names : ∀ cs, C.names cs = Lead52.termsAt C.priorTests cs.length
  lengths : ∀ f, (p.entries f).common.length = C.recipe.oldCommon + C.size
  width : ∀ f x, ((p.entries f).site x).length =
    C.recipe.oldLocal + (C.l.new.map C.layout.dim).sum + C.widths C.l.new
  stable : ∀ f g, Allowed C U M p f → Allowed C U M p g →
    (p.marks f).map Prod.fst = (p.marks g).map Prod.fst
  checked : ∀ f, Rank54.word C.tests C.program ((reportOf) f) ∧ C.check ((reportOf) f)
  sub : ∀ f us, us.Sublist p.xs →
    C.check (Value55.template (f ∘ p.rank) us (p.entries f) []).report

variable (ix : Index → Nat)
/-- The output slate reads the actual physical state, including the reply colours. -/
def goal : Goal B K := fun records updated =>
  ∃ (f : Nat → B) (g : Entries (Gamma U)),
    (∀ i, i < p.xs.length → C.l.prior (f i) = p.old i) ∧
    (Value55.selected V C.tests (f ∘ p.rank) p.tape g p.xs).report = (reportOf) f ∧
    (∀ x ∈ p.xs, records (ix x) = f (p.rank x)) ∧
    let new := Value55.selected V C.tests (f ∘ p.rank) p.tape g
    let prev := Value55.selected V C.priorTests (records ∘ ix) (updated ∘ ix)
      (Terminal57.retained g C.recipe.oldCommon C.recipe.oldLocal)
    (∀ x ∈ p.xs, Typed (.play C.s C.l) (updated (ix x))) ∧
    (∀ us, us.Sublist p.xs → C.recipe.back (Linear.divisible U) (new us) = prev us) ∧
    (∀ us vs, us.Sublist p.xs → vs.Sublist p.xs → ∀ u : Rules B,
      (Rules.prior C.recipe u).holds (Linear.divisible U) (new us) (new vs) →
        u.holds (Linear.divisible U) (prev us) (prev vs))

end EH26.Frame.Syntax60
