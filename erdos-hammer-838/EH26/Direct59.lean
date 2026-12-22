module

public import EH26.Pivot57

/-! The pivotType field of Game.Mixed from equalities of linear types
on every pair of allowed words, with no menu, symbols or order table.
The earlier columns are listed in reverse traversal order, as in a
history. Any source of the paired comparison can be used:
checked completeness pairs or a passing finite menu. -/

@[expose] public section
set_option linter.unusedSectionVars false
namespace EH26.Frame.Direct59
open Std Lean.Grind Linear Erdos838.Sweep
variable {Z B C Y G M F : Type}
    [IntModule M] [LT M] (g : Frame.Game Z B C Y G M (Row → Prop))

/-- Earlier columns at play ranks below i, most recent first. -/
def earlier (w : Nat → C) (i : Nat) : List M :=
  (List.range i).reverse.flatMap (g.col w)

/-- The comparison on every allowed word and compatible change.
The original side carries the selected option, the changed side the
common record. -/
def Pairs : Prop :=
  ∀ w : Nat → C, (∀ i, i < g.n → g.allowed i (w i)) →
    ∀ i, i < g.n → ∀ c, g.allowed i c →
      cone (g.lower w ++ (g.optionCol w i c ++ (earlier g w i ++ g.optionQ w i c))) =
      cone (g.lower (pivot w i c) ++ (g.col (pivot w i c) i ++
        (earlier g (pivot w i c) i ++ g.common (pivot w i c))))

theorem predicted_eq [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F]
    [OrderedRing F] [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
    [OrderedAdd G] (A : Frame.Atlas F C Z Y) (v : Valuation F G)
    (w : Nat → C) (h : List (Visit Z B)) (ord : Data.Ordered h) :
    (g.data A v).predicted w h = earlier g w h.length := by
  change h.flatMap (fun a => g.col w a.i) = _
  rw [earlier,← Frame.Pivot57.ranks h ord,List.flatMap_map]

/-- Game.Mixed.pivotType from Pairs and the sign agreement. -/
theorem pivotType [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F]
    [OrderedRing F] [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
    [OrderedAdd G] (A : Frame.Atlas F C Z Y) (v : Valuation F G)
    (pairs : Pairs g)
    (signs : ∀ w, (∀ i, i < g.n → g.allowed i (w i)) → g.signs w) :
    ∀ h w, Data.Ordered (Z:=Z) (B:=B) h → h.length < g.n →
    (∀ i, i < g.n → g.allowed i (w i)) → ∀ c, g.allowed h.length c →
      let w' := pivot w h.length c
      g.signs w' ∧
      cone (g.lower w ++ (g.optionCol w h.length c ++
        ((g.data A v).predicted w h ++ g.optionQ w h.length c))) =
      cone (g.lower w' ++ (g.col w' h.length ++
        ((g.data A v).predicted w' h ++ g.common w'))) := by
  intro h w ord hi allow c hc w'
  refine ⟨signs w' ?_,?_⟩
  · intro j hj
    by_cases eq : j = h.length
    · simpa [w',pivot,eq] using hc
    · simpa [w',pivot,eq] using allow j hj
  rw [predicted_eq g A v w h ord,predicted_eq g A v w' h ord]
  exact pairs w allow h.length hi c hc

/-- A passing finite menu with represented sides gives Pairs. So the
menu route of Pivot57 is one instance of this interface. -/
theorem of_menu {A r : Nat} {D L I : Type} [LE M] [LawfulOrderLT M] [IsLinearOrder M]
    [OrderedAdd M] [DecidableEq D] [DecidableEq L]
    (m : Frame.Pivot57.Menu A r D L I) (d : Sweep.Flags.Directions I)
    (o : Sweep.Pivot.OrderTable L) (code : C → Fin A)
    (passed : Sweep.Pivot.test m.table m.cat d o r = true)
    (rep : Frame.Pivot57.Represents m d o g code) : Pairs g := by
  intro w allow i hi c hc
  obtain ⟨l,q,ls,qs⟩ := rep w allow i hi c hc
  have cmp := m.all_words _ d o passed l q
  have e1 : ((m.entries (Frame.Pivot57.word g code w i hi c)).map l.value) =
      g.lower w ++ (g.optionCol w i c ++ (earlier g w i ++ g.optionQ w i c)) := by
    simp only [Frame.Pivot57.Menu.entries,List.map_append,ls.tests,ls.here,ls.last,earlier,
      List.map_flatMap]
    congr 3
    rw [List.flatMap_def,List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    exact fun j hj => ls.past j (List.mem_range.mp (List.mem_reverse.mp hj))
  have e2 : ((m.entries (Frame.Pivot57.word g code w i hi c)).map q.value) =
      g.lower (pivot w i c) ++ (g.col (pivot w i c) i ++
        (earlier g (pivot w i c) i ++ g.common (pivot w i c))) := by
    simp only [Frame.Pivot57.Menu.entries,List.map_append,qs.tests,qs.here,qs.last,earlier,
      List.map_flatMap]
    congr 3
    rw [List.flatMap_def,List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    exact fun j hj => qs.past j (List.mem_range.mp (List.mem_reverse.mp hj))
  rw [← e1,← e2]
  exact cmp

end EH26.Frame.Direct59
