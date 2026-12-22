module

public import EH26.Cert50Complete
public import EH26.Profile50Old

/-! Transport an entire boundary along any ordered-field
embedding between IVT fields. No density of the image is needed. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Cert50
open Std Lean.Grind Linear Natural Trajectory Min47 EH25.SweepOnline
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
variable {A B C F K : Type} [Lean.Grind.Field F] [LT F] [LE F] [LawfulOrderLT F]
  [IsLinearOrder F] [OrderedRing F] [Lean.Grind.Field K] [LT K] [LE K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K] (f : Map F K)

section
omit [LE F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]
  [LE K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

def copyTape (v : Tape F) : Tape K := fun d i => f.map (v d i)

theorem read_map (xs : List (Tape F)) : read (xs.map (copyTape f)) = f.env (read xs) := by
  funext d i j
  simp only [Trajectory.read,List.getElem?_map,Field.Embedding.env]
  cases xs[i]? with
  | none => exact (Review49.map_zero f).symm
  | some => rfl

end

variable (iv : P.IVT F) (ik : P.IVT K)

variable {s : Schedule A} {«recall» : C → A} {c : Index → C} {v : Index → Tape F}
  {a : Entries (Group F)} {T : Tests} {u : Rules C}

def Entries.map {G H : Type} (a : Entries G) (j : G → H) : Entries H :=
  ⟨a.common.map j,fun i => (a.site i).map j⟩

theorem actual_map (T : Tests) (v : Index → Tape F) (xs : List Index) :
    actual T (copyTape f ∘ v) xs = remap (embedded f).apply (actual T v xs) := by
  have tag (x : F) : sign (f.map x) = sign x := by
    have lt := (Basis49.mapped f).lt (x:=x) rfl (Basis49.mapped f).zero
    have eq := (Basis49.mapped f).eq (x:=x) rfl (Basis49.mapped f).zero
    unfold sign
    rw [lt,eq]
  rw [actual,← List.map_map,read_map]
  simp only [actual,remap,List.map_map,Function.comp_def,f.term,tag,map_value]

theorem selected_map (xs : List Index) :
    selected T c (copyTape f ∘ v) (a.map (embedded f).apply) xs =
      (selected T c v a xs).map (embedded f).apply := by
  have eq : actual T (copyTape f ∘ v) = fun ys => remap (embedded f).apply (actual T v ys) :=
    funext (actual_map f T v)
  rw [selected,eq]
  simp only [selected,Slate.map,Entries.map,List.map_map,Function.comp_def,remap,List.map_flatMap]

theorem Complete.extend (h : Complete s «recall» iv T c v a u) :
    Complete s «recall» ik T c (copyTape f ∘ v) (a.map (embedded f).apply) u := by
  refine ⟨h.dense,⟨fun i => Profile50.mapped_typed f _ (h.profile.typed i),
    fun _ _ _ m => False.elim m,?_⟩,?_⟩
  · intro xs m D
    have t := Profile50.mapped_coherent f iv ik D (h.profile.coherent xs m D)
    rw [List.map_map] at t
    exact t
  intro xs ys x y
  rw [selected_map,selected_map,Rules.natural (Natural.divisible iv)]
  exact h.valid xs ys x y

end EH26.Frame.Cert50
