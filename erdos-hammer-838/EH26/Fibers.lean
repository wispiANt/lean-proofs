module

public import EH26.GeoBlock
public import EH26.Iteration

@[expose] public section
namespace EH26.Splice
open EH26.Geo Erdos838.Geometry

variable {α β : Type}

theorem split_size (p : α → Bool) (xs : List α) :
    (xs.filter p).length + (xs.filter fun x => !(p x)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [h] <;> omega

/-- A counting form of pigeonhole that preserves the original list order. -/
theorem by_color [DecidableEq β] (xs : List α) (f : α → β) (ys : List β)
    (hit : ∀ x ∈ xs, f x ∈ ys) (n : Nat)
    (b : ∀ y ∈ ys, (xs.filter fun x => f x == y).length ≤ n) :
    xs.length ≤ ys.length * n := by
  induction ys generalizing xs with
  | nil => cases xs <;> simp_all <;> grind
  | cons y ys ih =>
    have hi := ih (xs.filter fun x => !(f x == y)) (by
      intro x hx
      obtain ⟨a,c⟩ := List.mem_filter.mp hx
      have t := hit x a
      simp at c t
      exact t.resolve_left c) (by
      intro z hz
      have p := b z (by simp [hz])
      exact Nat.le_trans (List.Sublist.length_le (List.Sublist.filter _ List.filter_sublist)) p)
    have h := b y (by simp)
    have k := split_size (fun x => f x == y) xs
    rw [List.length_cons,Nat.succ_mul]
    omega

theorem frequent [DecidableEq β] (xs : List α) (f : α → β) (ys : List β)
    (hit : ∀ x ∈ xs, f x ∈ ys) (pos : 0 < xs.length) :
    ∃ y ∈ ys, xs.length ≤ ys.length * (xs.filter fun x => f x == y).length := by
  obtain ⟨m,h,b⟩ := Geo.least (P:=fun n => ∀ y ∈ ys, (xs.filter fun x => f x == y).length ≤ n)
    ⟨xs.length,fun _ _ => List.length_filter_le ..⟩
  have c := by_color xs f ys hit m h
  apply Classical.byContradiction
  intro no
  cases m with
  | zero => rw [Nat.mul_zero] at c; omega
  | succ n =>
    apply Nat.not_succ_le_self n
    apply b
    intro y hy
    have k := h y hy
    by_cases e : (xs.filter fun x => f x == y).length = n+1
    · exact False.elim (no ⟨y,hy,by rw [e]; exact c⟩)
    omega

end EH26.Splice
