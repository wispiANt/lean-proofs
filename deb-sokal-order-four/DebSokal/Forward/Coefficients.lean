module

public import DebSokal.Forward.Expansion
public import DebSokal.Forward.Rescaling
public import DebSokal.Certificate.Positivity

/-!
# Sufficient signs for the forward coefficients

The shared constant form is strictly positive on supported quadruples. Each remaining
monomial has nonnegative weight for nonnegative offset and increment. The twenty-one weak
coefficient inequalities therefore suffice for the local forward assertion.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Four

structure Signs (l : List ℝ) : Prop where
  c01 : Good (eval (frame l) F01)
  c02 : Good (eval (frame l) F02)
  c03 : Good (eval (frame l) F03)
  c10 : Good (eval (frame l) F10)
  c11 : Good (eval (frame l) F11)
  c12 : Good (eval (frame l) F12)
  c13 : Good (eval (frame l) F13)
  c20 : Good (eval (frame l) F20)
  c21 : Good (eval (frame l) F21)
  c22 : Good (eval (frame l) F22)
  c23 : Good (eval (frame l) F23)
  c30 : Good (eval (frame l) F30)
  c31 : Good (eval (frame l) F31)
  c32 : Good (eval (frame l) F32)
  c33 : Good (eval (frame l) F33)
  c40 : Good (eval (frame l) F40)
  c41 : Good (eval (frame l) F41)
  c42 : Good (eval (frame l) F42)
  c50 : Good (eval (frame l) F50)
  c51 : Good (eval (frame l) F51)
  c60 : Good (eval (frame l) F60)

theorem local_from_signs (h : ∀ l : List ℝ, (∀ a ∈ l, 0 < a) → Signs l) :
    LocalForward := by
  intro l hl y t hy ht
  dsimp only
  unfold nextF
  have e := startF l y t
  dsimp only at e
  unfold stepF at e
  rw [e]
  intro i j k m u x v z w
  have p := h l hl
  have a := certified l hl i j k m u x v z w
  have add {B C : Quad} {s : ℝ} (r : 0 < B i j k m) (hs : 0 ≤ s) (hc : Good C) :
      0 < (B + s • C) i j k m :=
    add_pos_of_pos_of_nonneg r (mul_nonneg hs (hc _ _ _ _ x.le v.le z.le))
  unfold series
  refine add ?_ (by positivity) p.c60
  refine add ?_ (by positivity) p.c51
  refine add ?_ (by positivity) p.c50
  refine add ?_ (by positivity) p.c42
  refine add ?_ (by positivity) p.c41
  refine add ?_ (by positivity) p.c40
  refine add ?_ (by positivity) p.c33
  refine add ?_ (by positivity) p.c32
  refine add ?_ (by positivity) p.c31
  refine add ?_ (by positivity) p.c30
  refine add ?_ (by positivity) p.c23
  refine add ?_ (by positivity) p.c22
  refine add ?_ (by positivity) p.c21
  refine add ?_ (by positivity) p.c20
  refine add ?_ (by positivity) p.c13
  refine add ?_ (by positivity) p.c12
  refine add ?_ (by positivity) p.c11
  refine add ?_ (by positivity) p.c10
  refine add ?_ (by positivity) p.c03
  refine add ?_ (by positivity) p.c02
  refine add ?_ (by positivity) p.c01
  exact a

end DebSokal.Four
