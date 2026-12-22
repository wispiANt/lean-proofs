module

public import EH26.FrameFlat
public import EH26.FrameModel
public import EH26.FrameTransition

/-! Transition soundness starting at mixed tests on matched
tuples. The extra group entries are lifted together. The selected
answer projects old observations, new coordinates, earlier values
and new coefficient values, in exactly the pivot comparison order. -/

@[expose] public section
namespace EH26.Frame.Game
open Lean.Grind Std Erdos838.Sweep Linear
variable {F G : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F]
    [OrderedRing F] [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
    [OrderedAdd G]
variable {Z B C Y M : Type} [IntModule M] [LE M] [LT M] [LawfulOrderLT M]
    [IsLinearOrder M] [OrderedAdd M]
    (g : Game Z B C Y G M (Row → Prop)) (A : Atlas F C Z Y) (v : Valuation F G)

def Extra (w : Nat → C) (i : Nat) : List M :=
  A.colors.flatMap fun c => g.optionCol w i c ++ g.optionQ w i c

/-- Semantic mixed tests. Option entries for incompatible colors may
be padded arbitrarily. The terminal test is stated on the match. -/
structure Mixed : Prop where
  actual : g.utype = cone
  template : g.model = cone
  cells : ∀ i y, g.cell i y → A.frame y
  extensions : ∀ i, i < g.n → ∀ b, g.legal i b →
    g.allowed i (g.extend i b) ∧ g.answer i (g.extend i b) = b
  initial : ∃ w, (∀ i, i < g.n → g.allowed i (w i)) ∧ g.signs w ∧
    g.older.length = (g.lower w).length ∧ cone g.older = cone (g.lower w) ∧
    ∀ q : List G, q.length = (g.common w).length →
      cone (q ++ g.older) = cone (g.common w ++ g.lower w) →
      ∃ y, g.cell 0 y ∧ g.q y = q
  lengths : ∀ h w y, (g.data A v).Ready h w y →
    g.older.length = (g.lower w).length ∧
    ((g.data A v).actual w y h).length = ((g.data A v).predicted w h).length ∧
    (g.q y).length = (g.common w).length
  bounded : ∀ h w y, h.length < g.n → (g.data A v).Ready h w y →
    ∀ col q : C → List G,
      (∀ c, (col c).length = (g.optionCol w h.length c).length) →
      (∀ c, (q c).length = (g.optionQ w h.length c).length) →
      cone (A.colors.flatMap (fun c => col c ++ q c) ++
        (g.older ++ ((g.data A v).actual w y h ++ g.q y))) =
      cone (g.Extra A w h.length ++ (g.lower w ++ ((g.data A v).predicted w h ++ g.common w))) →
    ∀ r : List (Visit Z B), r ⊆ h → r.length ≤ bound A.dim A.colors →
      ∃ (z : Z) (out : C → Y), ∀ c, g.allowed h.length c →
        g.cell (h.length+1) (out c) ∧ A.valid h.length c z (out c) ∧
        A.u v h.length c z (out c) = col c ∧ g.q (out c) = q c ∧
        ∀ a ∈ r, Protects v (A.change (w a.i) y (out c))
          (values v (A.coords (w a.i) y a.i a.z))
  pivotType : ∀ h w, Data.Ordered (Z:=Z) (B:=B) h → h.length < g.n →
    (∀ i, i < g.n → g.allowed i (w i)) → ∀ c, g.allowed h.length c →
      let w' := pivot w h.length c
      g.signs w' ∧
      cone (g.lower w ++ (g.optionCol w h.length c ++
        ((g.data A v).predicted w h ++ g.optionQ w h.length c))) =
      cone (g.lower w' ++ (g.col w' h.length ++
        ((g.data A v).predicted w' h ++ g.common w')))
  terminal : ∀ h w y, (g.data A v).Ready h w y → h.length = g.n → g.goal h

omit [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
theorem reduced (d : Divisible G) (e : Divisible M) (sat : Saturated G)
    (h : g.Mixed A v) : g.Reduced A v := by
  refine ⟨h.cells,h.extensions,?_,?_,?_,h.terminal⟩
  · obtain ⟨w,allowed,signs,len,base,start⟩ := h.initial
    obtain ⟨q,lq,eq⟩ := lift_tuple d e sat base (g.common w)
    obtain ⟨y,cell,hy⟩ := start q lq eq
    refine ⟨w,y,allowed,cell,signs,?_⟩
    rw [hy,h.actual,h.template]
    exact ((Project.tail lq len).append (Project.head lq)).same eq
  · intro hist w y lt ready r sub size
    obtain ⟨old,past,common⟩ := h.lengths hist w y ready
    have base := ready.matchesType
    change g.utype (g.older ++ ((g.data A v).actual w y hist ++ g.q y)) =
      g.model (g.lower w ++ ((g.data A v).predicted w hist ++ g.common w)) at base
    rw [h.actual,h.template] at base
    obtain ⟨zs,len,all⟩ := lift_tuple d e sat base (g.Extra A w hist.length)
    obtain ⟨O⟩ := bundles A.colors (g.optionCol w hist.length) (g.optionQ w hist.length) zs len
    obtain ⟨z,out,ok⟩ := h.bounded hist w y lt ready O.col O.common
      (fun c => (O.first c (A.full c)).1) (fun c => (O.second c (A.full c)).1)
      (O.flatten len all (by simp only [List.length_append,old,past,common])) r sub size
    refine ⟨z,out,fun c hc => ?_⟩
    obtain ⟨cell,valid,col,q,protect⟩ := ok c hc
    refine ⟨cell,valid,?_,protect⟩
    rw [h.actual,h.template,col,q]
    exact O.project len all old past common c (A.full c)
  · intro hist w ord lt allow c hc
    rw [h.template]
    exact h.pivotType hist w ord lt allow c hc

open EH26.Trajectory

theorem power_sound {I : Type} (U : Ultra I) {cap : I → Nat} (tall : Tall U cap)
    (game : Game Z B C Y (Gamma U) M (Row → Prop)) (atlas : Atlas (Scalar U) C Z Y)
    (d : Divisible M) (mixed : game.Mixed atlas (valuation U)) :
    Wins game.legal game.goal game.n [] :=
  game.sound atlas (valuation U) (game.reduced atlas (valuation U)
    (divisible U) d (saturated U tall) mixed)

end EH26.Frame.Game
