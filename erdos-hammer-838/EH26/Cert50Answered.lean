module

public import EH26.Cert50Extend

/-! Semantic interface before elimination. Indices are in
traversal order. In particular an incoming cell need not be the one
immediately preceding i. The transition predicate sees no earlier Z.
The pivot relation uses the same joint-vector order as Frame.Game. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Cert50
open Std Lean.Grind Linear Trajectory Place49
open Erdos838.Sweep

structure Chart (F C Z Y : Type) [Field F] where
  dim : C → Nat
  colors : List C
  full : ∀ c, c ∈ colors
  frame : Y → Prop
  inSpan : Index → C → Z → Prop
  coords : (c : C) → Y → Index → Z → Col F (dim c)
  change : (c : C) → Y → Y → Mat F (dim c)
  identity : ∀ c y, frame y → ∀ r s, change c y y r s = delta F r s
  transforms : ∀ i c z y y', frame y → frame y' → inSpan i c z →
    coords c y' i z = act (change c y y') (coords c y i z)

variable {F A C G Z Y : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F]
  [IsLinearOrder F] [OrderedRing F] [IntModule G] [LE G] [LT G] [LawfulOrderLT G]
  [IsLinearOrder G] [OrderedAdd G]

/-- A common tuple, one local column per index, and one pair of option
tuples per index and color. Incompatible slots will never be read. -/
structure Scheme (F A C G Z Y : Type) [Field F] extends Chart F C Z Y where
  color : Index → C
  prior : C → A
  cell : Option Index → Y → Prop
  readQ : Y → List G
  q : List G
  u : (i : Index) → Col G (dim (color i))
  optionQ : Index → C → List G
  optionCol : Index → (b : C) → Col G (dim b)

def vector {d : Nat} (u : Col G d) := (List.finRange d).map u

namespace Scheme
variable (D : Scheme F A C G Z Y) (v : Valuation F G)

def allowed (i : Index) (b : C) := D.prior b = D.prior (D.color i)

def column (i : Index) (b : C) (z : Z) (y : Y) (u : Col G (D.dim b)) :=
  D.inSpan i b z ∧ (∀ r, 0 < D.coords b y i z r) ∧ values v (D.coords b y i z) = u

def offered (i : Index) (z : Z) (out : C → Y) :=
  ∀ b, D.allowed i b → D.cell (some i) (out b) ∧
    D.readQ (out b) = D.optionQ i b ∧ D.column v i b z (out b) (D.optionCol i b)

def safe (i : Index) (y : Y) (out : C → Y) (h : Index) :=
  ∀ b, D.allowed i b → Protects v (D.change (D.color h) y (out b)) (D.u h)

def Move (i : Index) (y : Y) (hs : List Index) :=
  ∃ (z : Z) (out : C → Y), D.offered v i z out ∧ ∀ h ∈ hs, D.safe v i y out h

def Bounded :=
  ∀ i k, Incoming i k → ∀ y, D.cell k y → D.readQ y = D.q →
    ∀ hs, (∀ h ∈ hs, h < i) → hs.length ≤ bound D.dim D.colors → D.Move v i y hs

def earlier (hs : List Index) := hs.reverse.flatMap fun h => vector (D.u h)

/-- All T' observations, in a fixed order (for example physical order),
are supplied by lower on the traversal list. The left vector contains
only the chosen option, even for an unchanged color. -/
def Pivots (lower : List Index → Marks G) :=
  ∀ ps i fs qs j gs, Increasing (ps ++ i::fs) → Increasing (qs ++ j::gs) →
    ps.map D.color = qs.map D.color → fs.map D.color = gs.map D.color →
    D.allowed i (D.color j) →
    let x := lower (ps ++ i::fs)
    let y := lower (qs ++ j::gs)
    x.map Prod.fst = y.map Prod.fst ∧
    cone (nonzero x ++ (vector (D.optionCol i (D.color j)) ++
      (D.earlier ps ++ D.optionQ i (D.color j)))) =
    cone (nonzero y ++ (vector (D.u j) ++ (D.earlier qs ++ D.q)))

end Scheme

structure Answered (D : Scheme F A C G Z Y) (v : Valuation F G)
    (lower : List Index → Marks G) : Prop where
  cells : ∀ k y, D.cell k y → D.frame y
  initial : ∃ y, D.cell none y ∧ D.readQ y = D.q
  bounded : D.Bounded v
  pivots : D.Pivots lower

end EH26.Frame.Cert50
