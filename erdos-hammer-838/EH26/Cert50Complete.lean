module

public import EH26.Cert50Ledger

/-! The painted colors are the full answer records.
Coherence sees only their projection to the surviving schedule. There
is no uniformity requirement on the accumulated group entries. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Cert50
open Std Lean.Grind Linear Natural Trajectory Min47
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni

abbrev Tests := List (Nat × Term)

variable {A C F K : Type} [Lean.Grind.Field F] [LT F] [LE F] [LawfulOrderLT F]
  [IsLinearOrder F] [OrderedRing F] [Lean.Grind.Field K] [LT K] [LE K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]
  {s : Schedule A} {«recall» : C → A} {c : Index → C} {v : Index → Tape F}
  {a : Entries (Group F)} {T : Tests} {u : Rules C} {iv : P.IVT F}

def actual (T : Tests) (v : Index → Tape F) (xs : List Index) : Marks (Group F) :=
  (T.filter (fun p => p.1 == xs.length)).map fun p =>
    let x := p.2.eval (ops F) (read (xs.map v))
    (sign x,Valued.value (value F) x)

def selected (T : Tests) (c : Index → C) (v : Index → Tape F)
    (a : Entries (Group F)) (xs : List Index) : Slate C (Group F) :=
  ⟨a.common,xs.map (fun i => (c i,a.site i)),(parts xs).flatMap (actual T v)⟩

def Satisfied (iv : P.IVT F) (T : Tests) (c : Index → C) (v : Index → Tape F)
    (a : Entries (Group F)) (u : Rules C) : Prop :=
  ∀ xs ys, Increasing xs → Increasing ys →
    u.holds (Natural.divisible iv) (selected T c v a xs) (selected T c v a ys)

structure Complete (s : Schedule A) («recall» : C → A) (iv : P.IVT F) (T : Tests)
    (c : Index → C) (v : Index → Tape F) (a : Entries (Group F)) (u : Rules C) : Prop where
  dense : Index.painted c
  profile : Profile s (fun _ _ => False) («recall» ∘ c) v
  valid : Satisfied iv T c v a u

theorem Complete.signs (h : Complete s «recall» iv T c v a u) {xs ys : List Index}
    (x : Increasing xs) (y : Increasing ys) (e : xs.map c = ys.map c) :
    (actual T v xs).map Prod.fst = (actual T v ys).map Prod.fst := by
  let B := {zs : List Index // Increasing zs ∧ zs.map c = xs.map c}
  let E (z : B) := read (z.val.map v)
  have unif : Uniform E := fun i j =>
    h.profile.indiscernible i.2.1 j.2.1 (by rw [← List.map_map,← List.map_map,i.2.2,j.2.2])
  have k := Valued.signs_eq unif ⟨xs,x,rfl⟩ ⟨ys,y,e.symm⟩
  have len : xs.length = ys.length := by simpa only [List.length_map] using congrArg List.length e
  simp only [actual,List.map_map,Function.comp_def,len]
  exact List.map_congr_left fun p _ => congrFun k p.2

def Entries.restrict {G : Type} (a : Entries G) (ι : Index → Index) : Entries G :=
  ⟨a.common,a.site ∘ ι⟩

theorem selected_restrict (ι : Index → Index) (xs : List Index) :
    selected T (c ∘ ι) (v ∘ ι) (a.restrict ι) xs = selected T c v a (xs.map ι) := by
  simp only [selected,Entries.restrict,List.map_map,Function.comp_def,parts_map,
    List.flatMap_map,actual,List.length_map]
  rfl

theorem Complete.restrict (h : Complete s «recall» iv T c v a u) (ι : Index → Index)
    (ord : ∀ i j, i < j → ι i < ι j) (paint : Index.painted (c ∘ ι)) :
    Complete s «recall» iv T (c ∘ ι) (v ∘ ι) (a.restrict ι) u := by
  have inc {xs : List Index} (m : Increasing xs) : Increasing (xs.map ι) :=
    List.pairwise_map.mpr (m.imp (fun t => ord _ _ t))
  refine ⟨paint,⟨fun i => h.profile.typed _,fun _ _ _ m => False.elim m,?_⟩,?_⟩
  · intro xs x D
    have k := h.profile.coherent _ (inc x) D
    rw [List.map_map] at k
    exact k
  intro xs ys x y
  rw [selected_restrict,selected_restrict]
  exact h.valid _ _ (inc x) (inc y)

/-- Exactly the equalities required of the leading-term rule.
Each expression sees only common entries and the indicated positions. -/
structure Exact (iv : P.IVT F) (c : Index → C) (v : Index → Tape F) (T : Tests)
    (a b : Entries (Group F)) (r : Recipe C) : Prop where
  common : b.common.take r.oldCommon = a.common
  site : ∀ i, (b.site i).take r.oldLocal = a.site i
  value : ∀ xs, Increasing xs →
    r.fill (Natural.divisible iv) b.common (xs.map (fun i => (c i,b.site i))) = actual T v xs

variable {r : Recipe C} {b : Entries (Group F)}

theorem Exact.reconstruct (h : Exact iv c v T a b r) (S : Tests) (w : Index → Tape F)
    {xs : List Index} (inc : Increasing xs) :
    r.back (Natural.divisible iv) (selected S c w b xs) = selected T c v a xs := by
  simp only [Recipe.back,selected,h.common,List.map_map,Function.comp_def,h.site,
    parts_map,List.flatMap_map]
  apply congrArg (Slate.mk _ _)
  unfold List.flatMap
  exact congrArg List.flatten (List.map_congr_left fun ys m =>
    h.value ys (List.Pairwise.sublist (parts_mem.mp m) inc))

/-- A backward step may change the tape, observation language, and
schedule. Previous word and pivot requirements are preserved together. -/
theorem Complete.step {B : Type} {t : Schedule B} {next : C → B} {S : Tests}
    {w : Index → Tape F} {more : Rules C} (h : Complete s «recall» iv T c v a u)
    (profile : Profile t (fun _ _ => False) (next ∘ c) w)
    (exactValues : Exact iv c v T a b r) (new : Satisfied iv S c w b more) :
    Complete t next iv S c w b (.both more (.prior r u)) := by
  refine ⟨h.dense,profile,fun xs ys x y => ?_⟩
  rw [Rules.holds,Rules.holds,exactValues.reconstruct S w x,exactValues.reconstruct S w y]
  exact ⟨new _ _ x y,h.valid _ _ x y⟩

end EH26.Frame.Cert50
