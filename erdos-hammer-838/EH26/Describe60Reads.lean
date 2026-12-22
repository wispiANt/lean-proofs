module

public import EH26.Describe60
public import EH26.Pivot58Symbols

/-! Lift a reading of the live occurrences to the complete list used by
the pivot checker. Only individual entry values and zeros are needed. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Describe60
open Std Lean.Grind Sweep Sweep.Flags Linear Group58 Joint55
variable {G A J I : Type} [IntModule G] [LT G]
    {d : Directions I} {ls : List J} {ts : List (Flags.Col J I)}

theorem leading_filter (d : Directions I) (keep : J → Bool) (ls : List J)
    (x : Flags.Col J I) (zero : ∀ j ∈ ls, keep j = false → ∀ i, x j i = 0) :
    d.leading x ls = d.leading x (ls.filter keep) := by
  induction ls with
  | nil => rfl
  | cons j js ih =>
    have rest := ih (fun k hk => zero k (List.mem_cons_of_mem _ hk))
    cases h : keep j with
    | true => simp only [List.filter_cons,h,if_true,Directions.leading,rest]
    | false =>
      rw [d.lead_skip _ _ _ ((d.vanishes _).mpr (zero j List.mem_cons_self h)),rest]
      simp [h]

def Supported (keep : J → Bool) (ls : List J) (ts : List (Flags.Col J I)) :=
  ∀ j ∈ ls, keep j = false → ∀ x ∈ ts, ∀ i, x j i = 0

def extend {keep : J → Bool} (supported : Supported keep ls ts)
    (s : Pivot54.Side d (ls.filter keep) ts G) : Pivot54.Side d ls ts G where
  value := s.value
  additive := s.additive
  negative x hx := by
    rw [leading_filter d keep ls x (fun j hj h i => vanish j i ts hx
      (fun y hy => supported j hj h y hy i))]
    exact s.negative x hx
  positive x hx := by
    rw [leading_filter d keep ls x (fun j hj h i => vanish j i ts hx
      (fun y hy => supported j hj h y hy i))]
    exact s.positive x hx

variable [LE G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G]
    {X : List G} {a : Report A}

open Trajectory
open scoped Classical
variable {B : Type} {D : B → Index → Index → G} {H : Anchors D} {k : A → G}

abbrev Name (A B : Type) := Bool × (A ⊕ B) × Nat

end EH26.Frame.Describe60
