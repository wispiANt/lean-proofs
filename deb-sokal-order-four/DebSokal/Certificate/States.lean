module

public import DebSokal.Certificate.Transitions

/-!
# Transition tests for a general table

A state table associates a signed form to each quadruple of natural numbers. The test
compares each formal action to the adjacent state. The support hypothesis `Short` makes
every state of total index at least seven empty.
-/

@[expose] public section

namespace DebSokal.Four

abbrev States := ℕ → ℕ → ℕ → ℕ → Form
def okStep (F : States) (a b c d : ℕ) : Bool :=
  let f := F a b c d
  actOn 0 f == F (a+1) b c d &&
  actOn 1 f == F a (b+1) c d &&
  actOn 2 f == F a b (c+1) d &&
  actOn 3 f == F a b c (d+1)

def Short (F : States) : Prop := ∀ {i j k l}, 7 ≤ i+j+k+l → F i j k l = []
end DebSokal.Four
