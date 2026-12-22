module

public import EH26.FrameMixed
public import EH26.ValuedDispatch

/-! Replace the initial and bounded mixed-witness obligations in the
moving-frame transition by accepted local clauses. The latter are
selected independently of the actual lift of the option vectors. -/

@[expose] public section
namespace EH26.Valued
open Std Lean.Grind EH26.Frame EH26.Frame.Linear
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field EH26.Sweep.Scalar.Field.Uni
open scoped Classical
variable {F G : Type} [Lean.Grind.Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F]
  [OrderedRing F] [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
  [OrderedAdd G] {v : Valuation F G}

open Erdos838.Sweep Trajectory
variable {Z B C Y M : Type} [IntModule M] [LE M] [LT M] [LawfulOrderLT M]
    [IsLinearOrder M] [OrderedAdd M]
    (g : Game Z B C Y G M (Row → Prop)) (A : Atlas F C Z Y) (v : Valuation F G)

abbrev Initial (w : Nat → C) := {q : List G // q.length = (g.common w).length}

structure Options (w : Nat → C) (i : Nat) where
  col : C → List G
  q : C → List G
  len : ∀ c, (col c).length = (g.optionCol w i c).length
  common : ∀ c, (q c).length = (g.optionQ w i c).length

def jointValues (h : List (Visit Z B)) (w : Nat → C) (y : Y)
    (p : Options g w h.length) :=
  A.colors.flatMap (fun c => p.col c ++ p.q c) ++
    (g.older ++ ((g.data A v).actual w y h ++ g.q y))

def move (h : List (Visit Z B)) (w : Nat → C) (y : Y) (r : List (Visit Z B))
    (p : Options g w h.length) :=
  ∃ (z : Z) (out : C → Y), ∀ c, g.allowed h.length c →
    g.cell (h.length+1) (out c) ∧ A.valid h.length c z (out c) ∧
    A.u v h.length c z (out c) = p.col c ∧ g.q (out c) = p.q c ∧
    ∀ a ∈ r, Protects v (A.change (w a.i) y (out c))
      (values v (A.coords (w a.i) y a.i a.z))

structure Symbolic : Prop where
  actual : g.utype = cone
  template : g.model = cone
  cells : ∀ i y, g.cell i y → A.frame y
  extensions : ∀ i, i < g.n → ∀ b, g.legal i b →
    g.allowed i (g.extend i b) ∧ g.answer i (g.extend i b) = b
  initial : ∃ w, (∀ i, i < g.n → g.allowed i (w i)) ∧ g.signs w ∧
    g.older.length = (g.lower w).length ∧ cone g.older = cone (g.lower w) ∧
    Clause.Checked v (g.common w ++ g.lower w)
      (fun q : Initial g w => q.val ++ g.older) (fun q => ∃ y, g.cell 0 y ∧ g.q y = q.val)
  lengths : ∀ h w y, (g.data A v).Ready h w y →
    g.older.length = (g.lower w).length ∧
    ((g.data A v).actual w y h).length = ((g.data A v).predicted w h).length ∧
    (g.q y).length = (g.common w).length
  bounded : ∀ h w y, h.length < g.n → (g.data A v).Ready h w y →
    ∀ r : List (Visit Z B), r ⊆ h → r.length ≤ bound A.dim A.colors →
    Clause.Checked v (g.Extra A w h.length ++
      (g.lower w ++ ((g.data A v).predicted w h ++ g.common w)))
      (jointValues g A v h w y) (move g A v h w y r)
  pivotType : ∀ h w, Data.Ordered (Z:=Z) (B:=B) h → h.length < g.n →
    (∀ i, i < g.n → g.allowed i (w i)) → ∀ c, g.allowed h.length c →
      let w' := pivot w h.length c
      g.signs w' ∧
      cone (g.lower w ++ (g.optionCol w h.length c ++
        ((g.data A v).predicted w h ++ g.optionQ w h.length c))) =
      cone (g.lower w' ++ (g.col w' h.length ++
        ((g.data A v).predicted w' h ++ g.common w')))
  terminal : ∀ h w y, (g.data A v).Ready h w y → h.length = g.n → g.goal h

omit [LE M] [LawfulOrderLT M] [IsLinearOrder M] [OrderedAdd M] in
theorem mixed (l : Laws v) (p : Symbolic g A v) : g.Mixed A v := by
  refine ⟨p.actual,p.template,p.cells,p.extensions,?_,p.lengths,?_,p.pivotType,p.terminal⟩
  · obtain ⟨w,a,b,c,d,t⟩ := p.initial
    exact ⟨w,a,b,c,d,fun q k eq => t.get l ⟨q,k⟩ eq⟩
  intro h w y lt ok col q t s eq r sub len
  exact (p.bounded h w y lt ok r sub len).get l ⟨col,q,t,s⟩ eq

theorem power_sound {I : Type} (U : Ultra I) {cap : I → Nat} (tall : Tall U cap)
    (game : Game Z B C Y (Gamma U) M (Row → Prop)) (atlas : Atlas (Scalar U) C Z Y)
    (d : Divisible M) (p : Symbolic game atlas (valuation U)) :
    Wins game.legal game.goal game.n [] :=
  Game.power_sound U tall game atlas d (mixed game atlas _ (second U tall) p)

end EH26.Valued
