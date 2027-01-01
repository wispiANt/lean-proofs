module

@[expose] public section
open Classical
namespace ExtentGap

abbrev Bits (n : Nat) := Fin n → Bool

def add {n} (x y : Bits n) : Bits n := fun i => x i ^^ y i

theorem add_cancel {n} (x y : Bits n) : add x (add x y) = y := by
  funext i
  simp [add]

def diff {n} (a : Bits n) (f : Bits n → Bool) (x : Bits n) :=
  f x ^^ f (add x a)

def Quadratic {n} (f : Bits n → Bool) :=
  ∀ a b c x, diff c (diff b (diff a f)) x = false

def Cubic {n} (f : Bits n → Bool) :=
  ∀ a, Quadratic (diff a f)

/-- Signed numerator on the graph of translation by a. -/
noncomputable def fiber {n} (f : Bits n → Bool) (a x y : Bits n) : Int :=
  if add x a = y then (if diff a f x then -1 else 1) else 0

def sign (b : Bool) : Int := if b then -1 else 1

theorem unique_shift {n} (x a y : Bits n) : add x a = y ↔ a = add x y := by
  constructor
  · rintro rfl
    exact (add_cancel x a).symm
  · rintro rfl
    exact add_cancel x y

theorem fiber_coeff {n} (f : Bits n → Bool) (x y a : Bits n) :
    fiber f a x y = if a = add x y then sign (f x) * sign (f y) else 0 := by
  simp only [fiber, unique_shift]
  split
  · subst a
    simp only [diff, add_cancel]
    cases f x <;> cases f y <;> decide
  · rfl

theorem disjoint {n} (f : Bits n → Bool) (x y a b : Bits n) (h : a ≠ b) :
    fiber f a x y * fiber f b x y = 0 := by
  rw [fiber_coeff, fiber_coeff]
  by_cases ha : a = add x y
  · rw [ite_eq_right (show b ≠ add x y from fun hb => h (ha.trans hb.symm)), Int.mul_zero]
  · rw [ite_eq_right ha, Int.zero_mul]

def pairAdd {n m} (x y : Bits n × Bits m) := (add x.1 y.1, add x.2 y.2)

/-- Affine embedding via preservation of the ternary operation x+y+z. -/
def Affine {α : Type} (op : α → α → α) {k} (e : Bits k → α) :=
  (∀ x y, e x = e y → x = y) ∧
  ∀ x y z, e (add (add x y) z) = op (op (e x) (e y)) (e z)

def graph {n} (a x : Bits n) := (x, add x a)

theorem graph_affine {n} (a : Bits n) : Affine pairAdd (graph a) := by
  refine ⟨fun _ _ h => congrArg Prod.fst h, ?_⟩
  intro x y z
  apply Prod.ext
  · rfl
  · funext i
    simp only [graph, pairAdd, add]
    cases x i <;> cases y i <;> cases z i <;> cases a i <;> rfl

theorem graph_phase {n} {f : Bits n → Bool} (hf : Cubic f) (a : Bits n) :
    ∃ q, Quadratic q ∧ ∀ x y,
      fiber f a x y = if graph a x = (x,y) then sign (q x) else 0 := by
  refine ⟨diff a f, hf a, ?_⟩
  intro x y
  simp [graph, fiber, sign]

end ExtentGap
