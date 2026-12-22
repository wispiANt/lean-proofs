module

public import EH26.Record78
public import EH26.Supply80

/-! A line of full colors with its field, and motions between lines. An
answered pass thins the line and extends the field. Everything already built
on the old line moves along: tapes, stored entries, exact recipes, checked
words and storage layouts. The private row may also be made wider. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Plan81
open Std Trajectory Cert50 Natural Linear Free80
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Min47 (Map)
set_option maxHeartbeats 1000000

/-- A painted line over one field. -/
structure Line (C : Type) where
  F : Type
  [field : Lean.Grind.Field F]
  [lt : LT F]
  [le : LE F]
  [law : LawfulOrderLT F]
  [linear : IsLinearOrder F]
  [ordered : Lean.Grind.OrderedRing F]
  iv : P.IVT F
  c : Index → C
  paint : Index.painted c
  nz : Nonzero (Group F)

attribute [instance] Line.field Line.lt Line.le Line.law Line.linear Line.ordered

variable {A B C : Type}

/-- A thinner line over a larger field. -/
structure Move (L M : Line C) where
  f : Map L.F M.F
  ix : Index → Index
  mono : ∀ i j, i < j → ix i < ix j
  col : M.c = L.c ∘ ix

def then' {F G H : Type} [Lean.Grind.Field F] [LT F] [Lean.Grind.Field G] [LT G]
    [Lean.Grind.Field H] [LT H] (f : Map F G) (g : Map G H) : Map F H where
  map := g.map ∘ f.map
  int n := (congrArg g.map (f.int n)).trans (g.int n)
  add a b := (congrArg g.map (f.add a b)).trans (g.add _ _)
  mul a b := (congrArg g.map (f.mul a b)).trans (g.mul _ _)
  lt a b := (g.lt _ _).trans (f.lt a b)
  eq a b := (g.eq _ _).trans (f.eq a b)

namespace Move
variable {L M N : Line C}

def comp (m : Move L M) (n : Move M N) : Move L N where
  f := then' m.f n.f
  ix := m.ix ∘ n.ix
  mono i j h := m.mono _ _ (n.mono i j h)
  col := by rw [n.col,m.col]; rfl

def tape (m : Move L M) (v : Index → Tape L.F) : Index → Tape M.F := copyTape m.f ∘ v ∘ m.ix
def entries (m : Move L M) (a : Entries (Group L.F)) : Entries (Group M.F) :=
  (a.restrict m.ix).map (embedded m.f).apply

theorem line (m : Move L M) {xs : List Index} (h : Increasing xs) : Increasing (xs.map m.ix) :=
  List.pairwise_map.mpr (h.imp fun t => m.mono _ _ t)

/-- Every invariant on the old line holds on the new one. -/
theorem complete (m : Move L M) {s : Schedule A} {«recall» : C → A} {T : Tests}
    {v : Index → Tape L.F} {a : Entries (Group L.F)} {u : Rules C}
    (h : Complete s «recall» L.iv T L.c v a u) :
    Complete s «recall» M.iv T M.c (m.tape v) (m.entries a) u := by
  have dense : Index.painted (L.c ∘ m.ix) := m.col ▸ M.paint
  have k := Complete.extend m.f L.iv M.iv (h.restrict m.ix m.mono dense)
  rw [m.col]
  exact k

theorem profile (m : Move L M) {s : Schedule A} {«recall» : C → A} {v : Index → Tape L.F}
    (h : Profile s (fun _ _ => False) («recall» ∘ L.c) v) :
    Profile s (fun _ _ => False) («recall» ∘ M.c) (m.tape v) :=
  (m.complete (T:=[]) (a:=⟨[],fun _ => []⟩) (u:=.check (fun _ => True) (fun _ _ => True))
    ⟨L.paint,h,fun _ _ _ _ => ⟨trivial,trivial⟩⟩).profile

theorem actual (m : Move L M) (T : Tests) (v : Index → Tape L.F) (xs : List Index) :
    Cert50.actual T (m.tape v) xs =
      remap (embedded m.f).apply (Cert50.actual T v (xs.map m.ix)) := by
  unfold tape
  rw [actual_map]
  simp only [remap,List.map_map,Cert50.actual,Function.comp_def,List.length_map]

/-- A checked word stays checked. -/
theorem checked (m : Move L M) {T : Tests} (r : C → A) {v : Index → Tape L.F}
    {a : Entries (Group L.F)} {w : Report A → Prop} (h : Checked T (r ∘ L.c) v a w) :
    Checked T (r ∘ M.c) (m.tape v) (m.entries a) w := by
  intro xs inc
  have k := h (xs.map m.ix) (m.line inc)
  rw [← selected_restrict] at k
  have e : r ∘ M.c = (r ∘ L.c) ∘ m.ix := by rw [m.col]; rfl
  unfold tape entries
  rw [e,selected_map,Slate.unchanged]
  exact k

/-- A recipe stays exact. -/
theorem exact (m : Move L M) {T : Tests} {v : Index → Tape L.F} {a b : Entries (Group L.F)}
    {r : Recipe C} (h : Exact L.iv L.c v T a b r) :
    Exact M.iv M.c (m.tape v) T (m.entries a) (m.entries b) r := by
  refine ⟨?_,fun i => ?_,fun xs inc => ?_⟩
  · simp only [entries,Entries.map,Entries.restrict,← List.map_take,h.common]
  · have k := h.site (m.ix i)
    simp only [entries,Entries.map,Entries.restrict,Function.comp_apply,← List.map_take,k]
  have e := h.value _ (m.line inc)
  rw [m.actual,← e]
  have k := (embedded m.f).rational (Natural.divisible L.iv) (Natural.divisible M.iv)
    (b.common ++ (xs.map m.ix).flatMap b.site)
  simp only [List.map_append,List.map_flatMap,List.flatMap_map] at k
  simp only [Recipe.fill,remap,entries,Entries.map,Entries.restrict,List.map_map,List.flatMap_map,
    Function.comp_def,m.col,k]
end Move

/-- A pass on the old line, seen on the new one. What a packet stores of it,
that is recipe, tests, sizes and canonical colors, is unchanged. -/
def moved {L M : Line C} (m : Move L M) (S : Supply L.iv L.c) : Supply M.iv M.c where
  B := S.B
  s := S.s
  «recall» := S.recall
  sec := S.sec
  left := S.left
  tests := S.tests
  tape := m.tape S.tape
  old := m.entries S.old
  new := m.entries S.new
  recipe := S.recipe
  width := S.width
  size i := (List.length_map _).trans (S.size _)
  profile := m.profile S.profile
  exact := m.exact S.exact

@[simp] theorem moved_common {L M : Line C} (m : Move L M) (S : Supply L.iv L.c) :
    (moved m S).new.common.length = S.new.common.length := List.length_map _

/-! ### Wider private rows -/

section wide
variable {F : Type} [Lean.Grind.Field F] [LT F]

/-- Unused columns are zero, and coherence does not mention the width. So a
deterministic row may be read with any larger width. -/
theorem wide {s : Schedule A} {l : Round A B} {T : EndTest A} {c : Index → A}
    {v : Index → Tape F} {n k : Nat} (le : n ≤ k)
    (h : Profile (.play s (Profile50.det l n)) T c v) :
    Profile (.play s (Profile50.det l k)) T c v :=
  ⟨fun i => ⟨(h.typed i).1,fun j hj => (h.typed i).2 j (Nat.le_trans le hj)⟩,h.tests,h.coherent⟩

/-- Forget the last pass. -/
theorem lower {s : Schedule A} {l : Round A B} {c : Index → B} {v : Index → Tape F}
    (h : Profile (.play s l) (fun _ _ => False) c v) :
    Profile s (fun _ _ => False) (l.prior ∘ c) (fun i => tail (v i)) := by
  refine ⟨fun i => (h.typed i).1,fun _ _ _ m => False.elim m,fun xs inc D => ?_⟩
  have k := (h.coherent xs inc D).1
  rw [List.map_map] at k
  exact k
end wide

end EH26.Frame.Plan81
