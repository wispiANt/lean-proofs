module

public import EH26.FrameDominance
public import EH26.Pivot57

/-! Construct one side of the finite pivot representation by summing
the readings of its individual ordered symbols. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Pivot58
open Std Lean.Grind Sweep Sweep.Flags
open scoped Classical
variable {J H G : Type} [IntModule G] [LE G] [LT G] [LawfulOrderLT G]
  [IsLinearOrder G] [OrderedAdd G]

structure Symbols (d : Directions H) (ls : List J) (G : Type)
    [IntModule G] [LE G] [LT G] [LawfulOrderLT G] where
  read : J → Coef H → G
  plus_eq : ∀ j ∈ ls, ∀ x y, read j (plus x y) = read j x + read j y
  sign_eq : ∀ j ∈ ls, ∀ x, d.sign x = polarity (read j x)
  smaller : ls.Pairwise fun j k => ∀ x y, read j x ≠ 0 →
    Tiny (magnitude (read k y)) (magnitude (read j x))

namespace Symbols
variable {d : Directions H} {ls : List J} (s : Symbols d ls G)

def value (x : Flags.Col J H) := aggregate ls fun j => s.read j (x j)

omit [IsLinearOrder G] [OrderedAdd G] in
theorem sum_eq (x y : Flags.Col J H) : s.value (add x y) = s.value x + s.value y := by
  suffices ∀ ts : List J, ts ⊆ ls →
      aggregate ts (fun j => s.read j (add x y j)) =
      aggregate ts (fun j => s.read j (x j)) + aggregate ts (fun j => s.read j (y j)) from
    this ls (by simp)
  intro ts
  induction ts with
  | nil => intro; simp [aggregate]; grind
  | cons j ts ih =>
    intro sub
    have e := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
    have a := s.plus_eq j (sub List.mem_cons_self) (x j) (y j)
    simp only [aggregate,List.foldr_cons,add] at e ⊢
    rw [a,e]
    grind

theorem lead (x : Flags.Col J H) : d.leading x ls = polarity (s.value x) := by
  suffices ∀ ts : List J, ts.Sublist ls → d.leading x ts =
      polarity (aggregate ts (fun j => s.read j (x j))) from this ls (.refl _)
  intro ts
  induction ts with
  | nil => intro; simp [Directions.leading,aggregate,polarity]
  | cons j ts ih =>
    intro sub
    have a := s.sign_eq j (sub.subset List.mem_cons_self) (x j)
    change _ = polarity (s.read j (x j) + aggregate ts (fun k => s.read k (x k)))
    by_cases z : s.read j (x j) = 0
    · have h : d.sign (x j) = none := by simp [a,z,polarity]
      rw [d.lead_skip _ _ _ h,z,AddCommMonoid.zero_add]
      exact ih ((List.sublist_cons_self _ _).trans sub)
    have pos : 0 < magnitude (s.read j (x j)) := by unfold magnitude; split <;> grind
    have dom := (List.pairwise_cons.mp (s.smaller.sublist sub)).1
    have h : d.sign (x j) ≠ none := by simp [a,polarity,z]
    rw [d.lead_nonzero _ _ _ h,a]
    exact (leading_sign (tiny_all pos (fun k hk => dom k hk _ _ z))).symm

def side (gs : List (Flags.Col J H)) : Pivot54.Side d ls gs G where
  value := s.value
  additive x y _ _ := s.sum_eq x y
  negative x _ := by rw [s.lead]; unfold polarity; split <;> grind
  positive x _ := by rw [s.lead]; unfold polarity; split <;> grind

end Symbols
end EH26.Frame.Pivot58
