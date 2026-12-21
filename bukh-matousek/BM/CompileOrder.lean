module

public import BM.Statement
public import BM.Compile

@[expose] public section

namespace BM.Compile
variable {c r : Nat}

theorem mem_names (n : Nat) (x : Name c r) : x ∈ names c r n ↔ Inside n x := by
  rcases x with i|⟨j,i⟩ <;> simp [names,Inside,List.finRange]

theorem mem_add (t : Table c r) (x z : Name c r) (ys : List (Name c r)) :
    z ∈ addName t x ys ↔ z = x ∨ z ∈ ys := by
  induction ys with
  | nil => simp [addName]
  | cons y ys ih =>
    rw [addName]
    split
    · simp
    split
    · next eq => simp [eq]
    simp [ih,or_left_comm]

theorem add_ordered {t : Table c r} (h : Valid t) (x : Name c r) (ys : List (Name c r))
    (s : ys.Pairwise (fun a b => above t a b = true)) :
    (addName t x ys).Pairwise (fun a b => above t a b = true) := by
  induction ys with
  | nil => simp [addName]
  | cons y ys ih =>
    have q := List.pairwise_cons.mp s
    rw [addName]
    split
    · next lt =>
      apply List.pairwise_cons.mpr
      refine ⟨?_,s⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact lt
      exact h.trans _ _ _ lt (q.1 z m)
    next ne =>
      split
      · exact s
      next eq =>
        refine List.pairwise_cons.mpr ⟨?_,ih q.2⟩
        intro z hz
        rcases (mem_add ..).mp hz with rfl|m
        · exact ((h.total _ _).resolve_left eq).resolve_left ne
        exact q.1 _ m

theorem mem_sorted (t : Table c r) (n : Nat) (x : Name c r) :
    x ∈ sorted t n ↔ Inside n x := by
  rw [← mem_names,sorted]
  induction names c r n <;> simp_all [mem_add]

theorem ordered {t : Table c r} (h : Valid t) (n : Nat) :
    (sorted t n).Pairwise (fun x y => above t x y = true) := by
  unfold sorted
  induction names c r n with
  | nil => simp
  | cons x xs ih => exact add_ordered h _ _ ih

theorem nodup {t : Table c r} (h : Valid t) (n : Nat) : (sorted t n).Nodup := by
  apply List.Pairwise.imp _ (ordered h n)
  intro a b ab e
  subst b
  simp [h.irrefl] at ab

end BM.Compile
