module

public import EH26.Round53

/-! Rank guards. A color predicate alone cannot distinguish
two visits with the same color. Give the discrete guards the physical
rank as well, leaving the field and group lookup tables unchanged. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Rank54
open Std Lean.Grind Linear Natural Trajectory Cert50 Valued
open Valued.Indexed hiding Index Source
open Word53
variable {F C : Type} [Lean.Grind.Field F] [LT F] [LE F] [LawfulOrderLT F]
  [IsLinearOrder F] [OrderedRing F]

abbrev Program (C : Type) := Word53.Source (Nat × C)

def guards {n : Nat} (c : Fin n → C) (g : List (Nat × C) → Prop) (is : List (Fin n)) :=
  g (is.map fun i => (i.val,c i))

def holds (p : Program C) (c : Index → C) (v : Index → Tape F) (a : Entries (Group F))
    (xs : List Index) :=
  ∀ i : Fin xs.length, p.holds (Natural.value F) (world (data xs v a))
    (guards (c ∘ xs.get)) (fun _ => i)

def run (T : Tests) (p : Program C) (r : Report C) (n : Nat) (h : n = r.colors.length) :=
  ∀ i : Fin n, (p.compile ()).holds (guards (r.colors.get ∘ Fin.cast h))
    (tests (table T r)) (fun _ => i)

def word (T : Tests) (p : Program C) (r : Report C) := run T p r _ rfl

theorem cast_run (T : Tests) (p : Program C) (r : Report C) (n : Nat)
    (h : n = r.colors.length) : word T p r ↔ run T p r n h := by subst n; rfl

variable (T : Tests) (c : Index → C) (v : Index → Tape F) (a : Entries (Group F))
  (xs : List Index)

theorem tables {p : Indexed.Index Unit (List (Nat × C) → Prop) Code}
    (h : gather p ⊆ T) : Uses (Correct (Natural.value F) (world (data xs v a))
      (table T (Cert50.selected T c v a xs).report)) p := by
  induction p with
  | literal | guard => trivial
  | atom => exact Word53.correct T c v a xs _ _ _ h
  | neg _ ih | block _ _ ih => exact ih h
  | both p q ih jh => exact ⟨ih (fun _ m => h (List.mem_append_left _ m)),
      jh (fun _ m => h (List.mem_append_right _ m))⟩

theorem word_iff (law : Laws (Natural.value F)) (p : Program C) (sub : Word53.lower p ⊆ T) :
    word T p (Cert50.selected T c v a xs).report ↔ holds p c v a xs := by
  let r := (Cert50.selected T c v a xs).report
  have e : xs.length = r.colors.length := by simp [r,Cert50.selected,Slate.report]
  have k : r.colors.get ∘ Fin.cast e = c ∘ xs.get := by
    funext i
    simp [r,Cert50.selected,Slate.report]
    rfl
  rw [cast_run T p r _ e,run,k]
  exact forall_congr' fun i => Indexed.Source.compile_iff _ law _ _ _
    (List.finRange xs.length) listed _ () p (tables T c v a xs sub)

end EH26.Frame.Rank54
