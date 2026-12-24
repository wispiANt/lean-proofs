module

public import OddHulls.D.Search

/-! The search `far` for `n = 14`, in the kernel, one theorem for each of the first two open cells and one for the
rest. This keeps each theorem below ten million operations. `Small.lean` puts them together. -/

@[expose] public section

set_option autoImplicit false
namespace OddHulls.D.Search

/-- What `visit` does with the open cell `a` when the cells `rest` follow. -/
noncomputable def branch (thin : Bool) (T j : Nat) (K H : List Nat) (a : Nat) (rest seen : List Nat) : Bool :=
  app (insert a H) [] fun H => cond (ok T j (a :: K) H) true
    (app (fresh thin (a :: K) seen a) [] fun new => app rest new fun todo => app new seen fun seen =>
      visit thin T j (a :: K) H todo seen)

theorem visit_cons (thin : Bool) (T j : Nat) (K H : List Nat) (a : Nat) (rest seen : List Nat) :
    visit thin T (j + 1) K H (a :: rest) seen = cond (branch thin T j K H a rest seen) (visit thin T (j + 1) K H rest seen) false := rfl

theorem far14a : branch true (L 68 39) 10 far far 8521825 [8263650, 9042015, 8779870] (farTodo ++ far) = true := by decide +kernel
theorem far14b : branch true (L 68 39) 10 far far 8263650 [9042015, 8779870] (farTodo ++ far) = true := by decide +kernel
theorem far14c : visit true (L 68 39) 11 far far [9042015, 8779870] (farTodo ++ far) = true := by decide +kernel

theorem far14 : visit true (L 68 39) 11 far far farTodo (farTodo ++ far) = true := by
  rw [show farTodo = 8521825 :: 8263650 :: [9042015, 8779870] from rfl, visit_cons,
    show 8521825 :: 8263650 :: [9042015, 8779870] ++ far = farTodo ++ far from rfl,
    far14a, Bool.cond_true, visit_cons, far14b, Bool.cond_true, far14c]

end OddHulls.D.Search
