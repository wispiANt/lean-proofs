module

public import EH25.OptDovetail
public import EH26.EnumCodec
public import EH26.GeoCap
public import EH26.Growth

/-! Enumerate all rational laws without fixing the truncation or a
minimum admissible entropy. Coordinates outside the menu are zero. -/

@[expose] public section
namespace EH26.Cofinal
open EH25.Opt Erdos838.Core EH26.Sweep.Scalar.Field.Uni.R.Enum

def palette (n : Nat) := (List.range (n+1)).map Code.Codec.rational.atIndex

theorem capture {α : Type} (xs : List α) (f : α → Rat) :
    ∃ N, ∀ n ≥ N, ∀ i ∈ xs, f i ∈ palette n := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons x xs ih =>
    obtain ⟨N,s⟩ := ih
    obtain ⟨k,e⟩ := Code.Codec.rational.full (f x)
    refine ⟨N+k,fun n hn i m => ?_⟩
    rcases List.mem_cons.mp m with rfl|m
    · exact List.mem_map.mpr ⟨k,List.mem_range.mpr (by omega),e⟩
    · exact s n (by omega) _ m

def laws (is : List Nat) (n : Nat) :=
  (tables 0 (fun _ => palette n) is).filter fun f =>
    (is.all fun i => decide (0 ≤ f i)) && decide (total is f ≤ 1)

theorem laws_iff {is : List Nat} (nd : is.Nodup) (n : Nat) (f : Nat → Rat) :
    f ∈ laws is n ↔ Law is f ∧ ∀ i ∈ is, f i ∈ palette n := by
  simp only [laws,List.mem_filter,tables_iff _ _ _ nd,Bool.and_eq_true,List.all_eq_true,
    decide_eq_true_eq,Law]
  grind

def points (u : Menu) (n : Nat) : List Point :=
  (laws u.d.entries n).flatMap fun w =>
    (tables (fun _ => 0) (fun i => (laws u.d.letters n).filter (u.allowed i))
      u.d.entries).map fun law => ⟨w,law⟩

theorem points_iff {u : Menu} {B : Rat} (r : u.Regular B) (n : Nat) (p : Point) :
    p ∈ points u n ↔ u.Domain p ∧ (∀ i ∈ u.d.entries, p.w i ∈ palette n) ∧
      ∀ i ∈ u.d.entries, ∀ j ∈ u.d.letters, p.law i j ∈ palette n := by
  cases p with
  | mk w f =>
    simp only [points,List.mem_flatMap,List.mem_map,Assignment.mk.injEq]
    simp [tables_iff _ _ _ r.entries,laws_iff r.entries,laws_iff r.nodup,Menu.Domain]
    grind

theorem points_full {u : Menu} {B : Rat} (r : u.Regular B) (p : Point) (h : u.Domain p) :
    ∃ n, p ∈ points u n := by
  obtain ⟨j,hj⟩ := capture u.d.entries p.w
  obtain ⟨k,hk⟩ := capture (EH25.SweepCodes.product u.d.entries u.d.letters)
    (fun z => p.law z.1 z.2)
  exact ⟨j+k,(points_iff r _ p).mpr ⟨h,hj _ (by omega),fun _ m _ e =>
    hk _ (by omega) _ (EH25.SweepCodes.prod_mem m e)⟩⟩

end EH26.Cofinal
