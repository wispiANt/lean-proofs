module

public import EH26.Slots55

/-! Dispatch by the color at a named rank. Each compatible color
gets its own existential tuple after binding a single shared row. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Dispatch55
open Std Trajectory Place49 Cert50 Natural Valued Rank54
open Valued.Indexed hiding Index Source
variable {F B : Type} [Lean.Grind.Field F] [LT F] [LE F] [LawfulOrderLT F]
  [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {N : Nat} (w : World Unit (Fin N) F (Group F)) (c : Fin N → B)
  (ρ : Nat → Fin N)

local notation "sat" => Indexed.Source.holds (Natural.value F) w (guards c)

def whenAt (k : Nat) (P : B → Prop) (p : Program B) : Program B :=
  .neg (.both (.guard (fun xs => ∃ j b, xs = [(j,b)] ∧ P b) [k]) (.neg p))

theorem when_iff (k : Nat) (P : B → Prop) (p : Program B) :
    sat ρ (whenAt k P p) ↔ (P (c (ρ k)) → sat ρ p) := by
  simp [whenAt,Indexed.Source.holds,guards,not_and]

def dispatch (bs : List B) (k : Nat) (p : B → Program B) : Program B :=
  allOf (fun b => whenAt k (fun t => t = b) (p b)) bs

theorem dispatch_iff (bs : List B) (full : ∀ b, b ∈ bs) (k : Nat) (p : B → Program B) :
    sat ρ (dispatch bs k p) ↔ sat ρ (p (c (ρ k))) := by
  simp only [dispatch,all_iff,when_iff]
  exact ⟨fun h => h _ (full _) rfl,fun h _ _ e => e ▸ h⟩

def implies (p q : Program B) : Program B := .neg (.both p (.neg q))

theorem implies_iff (p q : Program B) :
    sat ρ (implies p q) ↔ (sat ρ p → sat ρ q) := by
  simp [implies,Indexed.Source.holds,not_and]

def universal (n : Nat) (p : Program B) : Program B :=
  .neg (Sweep53.fields n (.neg p))

theorem universal_iff (n : Nat) (p : Program B) :
    sat ρ (universal n p) ↔ ∀ y : List F, y.length = n →
      p.holds (Natural.value F) (Sweep53.bindWorld w y) (guards c) ρ := by
  simp only [universal,Indexed.Source.holds,Sweep53.fields_iff,not_exists,not_and,Classical.not_not]

end EH26.Frame.Dispatch55
