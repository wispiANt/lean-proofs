module

public import EH26.Actual55

/-! Decode a bounded visit in a candidate word. Ranks in the word
refer to physical positions, even in a backward sweep. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Visit56
open Std Trajectory Cert50 Valued Rank54 Dispatch55
open Valued.Indexed hiding Index Source
variable {K G B : Type} [Lean.Grind.Field K] [LT K] [LE K]
  [Lean.Grind.IntModule G] [LE G] [LT G]
  {N : Nat} (ν : Valuation K G) (w : World Unit (Fin N) K G)
  (c : Fin N → B) (ρ : Nat → Fin N)

local notation "sat" => Indexed.Source.holds ν w (guards c)

theorem all {X : Type} (f : X → Program B) (xs : List X) :
    sat ρ (allOf f xs) ↔ ∀ x ∈ xs, sat ρ (f x) := by
  induction xs with
  | nil => simp [allOf,Indexed.Source.holds]
  | cons x xs ih => simp [allOf,Indexed.Source.holds,ih]

theorem guard_at (k : Nat) (P : B → Prop) (p : Program B) :
    sat ρ (whenAt k P p) ↔ (P (c (ρ k)) → sat ρ p) := by
  simp [whenAt,Indexed.Source.holds,guards,not_and]

theorem choose (bs : List B) (full : ∀ b, b ∈ bs) (k : Nat) (p : B → Program B)
    (ok : sat ρ (dispatch bs k p)) : sat ρ (p (c (ρ k))) := by
  rw [dispatch,all] at ok
  exact (guard_at _ _ _ _ _ _ _).mp (ok _ (full _)) rfl

theorem visit_at (back : Bool) (cap : Nat) (p : Bool → Nat → Program B)
    (ok : sat ρ (moves back cap p)) (pred : Bool) (n : Nat) (le : n ≤ cap)
    (z : Nat → Fin N) (h : legal back pred n (ρ 0) z) :
    sat (stack (n+1) z ρ) (p pred n) := by
  simp only [moves,all,List.mem_range,Nat.lt_succ_iff] at ok
  have check := ok pred (by cases pred <;> simp) n le
  have allow : sat (stack (n+1) z ρ) (restrict back pred n) := by
    unfold legal at h
    cases pred <;> simp [restrict,Indexed.Source.holds,all,guards,Rank54.guard,stack] at * <;> grind
  simp only [visit,Indexed.Source.holds,not_exists,not_and,Classical.not_not] at check
  exact check z allow

end EH26.Frame.Visit56
