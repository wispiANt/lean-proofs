module

public import EH26.SweepBasis

/-! An explicit independence test for each designated sublist in a
common rational basis, using augmented columns with an identity block. -/

@[expose] public section
namespace EH26.Sweep.Flags
variable {L I : Type}

def dot (f : Nat → Rat) (u : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n+1 => dot f u n + u n * f n

theorem dot_zero (f : Nat → Rat) (n : Nat) : dot f (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [dot,ih]; grind

theorem dot_add (f u v : Nat → Rat) (n : Nat) :
    dot f (fun j => u j + v j) n = dot f u n + dot f v n := by
  induction n with
  | zero => simp only [dot]; grind
  | succ n ih => simp only [dot,ih]; grind

theorem dot_scale (f u : Nat → Rat) (r : Rat) (n : Nat) :
    dot f (fun j => r * u j) n = r * dot f u n := by
  induction n with
  | zero => simp only [dot]; grind
  | succ n ih => simp only [dot,ih]; grind

def indicator (i j : Nat) : Rat := if i = j then 1 else 0

theorem dot_one (f : Nat → Rat) (i n : Nat) :
    dot f (indicator i) n = if i < n then f i else 0 := by
  induction n with
  | zero => simp [dot]
  | succ n ih =>
    rw [dot,ih,indicator]
    split <;> split <;> split <;> grind

theorem one_dot (u : Nat → Rat) (i n : Nat) :
    dot (indicator i) u n = if i < n then u i else 0 := by
  induction n with
  | zero => simp [dot]
  | succ n ih =>
    rw [dot,ih,indicator]
    split <;> split <;> split <;> grind

def linear (f : Nat → Col L I) (u : Nat → Rat) (n : Nat) : Col L I :=
  fun l i => dot (fun j => f j l i) u n

theorem span_linear (f : Nat → Col L I) (u : Nat → Rat) (n : Nat)
    (gs : List (Col L I)) (inside : ∀ j, j < n → f j ∈ gs) :
    Span gs (linear f u n) := by
  induction n with
  | zero => exact .nil
  | succ n ih => exact .sum (ih (fun j hj => inside j (by omega))) (.scale _ (.gen (inside n (by omega))))

theorem linear_span (f : Nat → Col L I) (n : Nat) (x : Col L I)
    (hx : Span ((List.range n).map f) x) : ∃ u, x = linear f u n := by
  induction hx with
  | nil => exact ⟨fun _ => 0,by funext l i; exact (dot_zero _ _).symm⟩
  | gen h =>
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    refine ⟨indicator j,?_⟩
    funext l i
    simp only [linear,dot_one,if_pos (List.mem_range.mp hj)]
  | sum _ _ ix iy =>
    obtain ⟨u,rfl⟩ := ix
    obtain ⟨v,rfl⟩ := iy
    exact ⟨fun j => u j + v j,by funext l i; exact (dot_add _ _ _ _).symm⟩
  | scale r _ ix =>
    obtain ⟨u,rfl⟩ := ix
    exact ⟨fun j => r * u j,by funext l i; exact (dot_scale _ _ _ _).symm⟩

namespace Independence
variable (basis : Enum I) (n : Nat) (v : Nat → Coef I)

def Independent := ∀ u : Nat → Rat, (∀ i, dot (fun j => v j i) u n = 0) →
  ∀ j, j < n → u j = 0

def augment (j : Nat) : Col Unit (I ⊕ Nat) := fun _ a =>
  match a with
  | .inl i => v j i
  | .inr k => indicator k j

def dependencies :=
  kernel () (basis.list.map Sum.inl) ((List.range n).map (augment v))

theorem dependencies_iff (x : Col Unit (I ⊕ Nat)) :
    Span (dependencies basis n v) x ↔
      ∃ u, x = linear (augment v) u n ∧ ∀ i, dot (fun j => v j i) u n = 0 := by
  rw [dependencies,kernel_iff]
  simp only [List.forall_mem_map,basis.all,true_implies]
  constructor
  · rintro ⟨span,van⟩
    obtain ⟨u,rfl⟩ := linear_span _ _ _ span
    exact ⟨u,rfl,van⟩
  · rintro ⟨u,rfl,van⟩
    exact ⟨span_linear _ _ _ _ (fun _ h => List.mem_map_of_mem (List.mem_range.mpr h)),van⟩

def check :=
  (dependencies basis n v).all fun x =>
    (List.range n).all fun j => decide (x () (.inr j) = 0)

theorem check_iff : check basis n v = true ↔ Independent n v := by
  simp only [check,List.all_eq_true,List.mem_range,decide_eq_true_eq]
  constructor
  · intro h u hu j hj
    have span := (dependencies_iff basis n v _).mpr ⟨u,rfl,hu⟩
    have z := vanish () (.inr j) _ span (fun x hx => h x hx j hj)
    change dot (indicator j) u n = 0 at z
    rwa [one_dot,if_pos hj] at z
  · intro h x hx j hj
    obtain ⟨u,rfl,van⟩ := (dependencies_iff basis n v x).mp (.gen hx)
    change dot (indicator j) u n = 0
    rw [one_dot,if_pos hj]
    exact h u van j hj

end Independence
end EH26.Sweep.Flags
