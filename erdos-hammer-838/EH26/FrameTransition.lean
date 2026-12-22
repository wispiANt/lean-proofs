module

public import EH26.FrameAtlas

/-! Convert simultaneous tests at the lifted value tuple into
the actual alternating game theorem. Every compatible color is offered
the same move, including compatible colors with identical replies. -/

@[expose] public section
namespace EH26.Frame
open Lean.Grind Std Erdos838.Sweep

structure Game (Z B C Y G M T : Type) where
  n : Nat
  legal : Nat → B → Prop
  goal : List (Visit Z B) → Prop
  allowed : Nat → C → Prop
  answer : Nat → C → B
  extend : Nat → B → C
  cell : Nat → Y → Prop
  signs : (Nat → C) → Prop
  older : List G
  q : Y → List G
  utype : List G → T
  model : List M → T
  lower : (Nat → C) → List M
  common : (Nat → C) → List M
  col : (Nat → C) → Nat → List M
  optionQ : (Nat → C) → Nat → C → List M
  optionCol : (Nat → C) → Nat → C → List M

namespace Game
variable {F G : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F]
    [OrderedRing F] [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
    [OrderedAdd G]
variable {C Z B Y M T : Type} (g : Game Z B C Y G M T) (A : Atlas F C Z Y)
    (v : Valuation F G)

def data : Data Z B C Y G M T (Shape A.dim) where
  n := g.n
  legal := g.legal
  goal := g.goal
  allowed := g.allowed
  answer := g.answer
  extend := g.extend
  cell := g.cell
  valid := A.valid
  signs := g.signs
  older := g.older
  q := g.q
  u := A.u v
  sig := g.utype
  model := g.model
  lower := g.lower
  common := g.common
  col := g.col
  optionQ := g.optionQ
  optionCol := g.optionCol
  shapes := shapes A.dim A.colors
  test := A.tests v

/-- At the current parameter the old history contributes only its
coordinate values and labels. The incoming q is absent from the type
compared at the pivot. -/
def Transition (h : List (Visit Z B)) (w : Nat → C) (y : Y)
    (r : List (Visit Z B)) : Prop :=
  ∃ (z : Z) (out : C → Y), ∀ c, g.allowed h.length c →
    g.cell (h.length+1) (out c) ∧ A.valid h.length c z (out c) ∧
    g.utype (g.older ++ (A.u v h.length c z (out c) ++
      ((g.data A v).actual w y h ++ g.q (out c)))) =
    g.model (g.lower w ++ (g.optionCol w h.length c ++
      ((g.data A v).predicted w h ++ g.optionQ w h.length c))) ∧
    ∀ a ∈ r, Protects v (A.change (w a.i) y (out c))
      (values v (A.coords (w a.i) y a.i a.z))

/-- Semantic assumptions after elimination and joint lifting.
The comparison vectors are compared by their full linear types. -/
structure Reduced : Prop where
  cells : ∀ i y, g.cell i y → A.frame y
  extensions : ∀ i, i < g.n → ∀ b, g.legal i b →
    g.allowed i (g.extend i b) ∧ g.answer i (g.extend i b) = b
  initial : ∃ w y, (∀ i, i < g.n → g.allowed i (w i)) ∧
    g.cell 0 y ∧ g.signs w ∧ g.utype (g.older ++ g.q y) = g.model (g.lower w ++ g.common w)
  bounded : ∀ h w y, h.length < g.n → (g.data A v).Ready h w y →
    ∀ r : List (Visit Z B), r ⊆ h → r.length ≤ bound A.dim A.colors → g.Transition A v h w y r
  pivotType : ∀ h w, Data.Ordered (Z:=Z) (B:=B) h → h.length < g.n →
    (∀ i, i < g.n → g.allowed i (w i)) → ∀ c, g.allowed h.length c →
      let w' := pivot w h.length c
      g.signs w' ∧
      g.model (g.lower w ++ (g.optionCol w h.length c ++
        ((g.data A v).predicted w h ++ g.optionQ w h.length c))) =
      g.model (g.lower w' ++ (g.col w' h.length ++
        ((g.data A v).predicted w' h ++ g.common w')))
  terminal : ∀ h w y, (g.data A v).Ready h w y → h.length = g.n → g.goal h

theorem certificate (H : g.Reduced A v) : (g.data A v).Certificate := by
  classical
  refine ⟨H.extensions,?_,A.total v,?_,?_,?_,H.terminal⟩
  · obtain ⟨w,y,ha,hc,hs,hm⟩ := H.initial
    exact ⟨w,y,ha,trivial,by simp,by simp,hc,hs,hm⟩
  · intro h w y lt ready r sub len
    change r.length ≤ (shapes A.dim A.colors).length at len
    rw [shape_count] at len
    obtain ⟨z,out,ok⟩ := H.bounded _ _ _ lt ready _ sub len
    let next := fun b => if g.legal h.length b then out (g.extend h.length b) else y
    refine ⟨(z,next),?_,?_⟩
    · intro b hb
      change g.legal h.length b at hb
      have nh : next b = out (g.extend h.length b) := if_pos hb
      obtain ⟨cell,valid,match',_⟩ := ok _ (H.extensions _ lt b hb).1
      have nc : g.cell (h.length+1) (next b) := by rwa [nh]
      refine ⟨nc,?_,?_⟩
      · dsimp only [data]
        rwa [nh]
      · simp only [data,nh] at *
        exact match'
    · intro s hs a ha
      refine (A.tests_iff v w y a (z,next)).mpr ?_ s hs
      intro b
      change Protects v (A.change (w a.i) y (next b)) _
      unfold next
      split
      next hb => exact (ok _ (H.extensions _ lt b hb).1).2.2.2 _ ha
      next =>
        intro i j ne
        have e := A.identity (w a.i) y (H.cells _ _ ready.cell) i j
        exact False.elim (ne (by unfold error; rw [e]; grind))
  · intro h w y p ready opt a ha checks b hb
    exact A.stable v (H.cells _ _ ready.cell) (H.cells _ _ (opt b hb).1)
      (ready.valid _ ha) ((A.tests_iff v w y a p).mp checks b)
  · intro h w y ready lt
    exact H.pivotType h w ready.ordered lt ready.allowed

theorem sound (H : g.Reduced A v) : Wins g.legal g.goal g.n [] :=
  (g.data A v).sound (g.certificate A v H)

end Game
end EH26.Frame
