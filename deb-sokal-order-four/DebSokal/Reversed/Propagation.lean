module

public import DebSokal.Reversed.Interpolation
public import DebSokal.Reversed.Checks.Increment
public import DebSokal.Reversed.Checks.Offset
public import DebSokal.Reversed.Checks.Mixed
public import DebSokal.Reversed.Checks.Quadratic

/-!
# Propagation of the four reversal forms

Combine each checked simplex with its support bound. For every root list the corresponding
table evaluation is the iteration from its empty-list value.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Four
lemma prop00 : Propagates table := stage_eq
lemma prop01 : Propagates tab01 := follow short01 go01
lemma prop10 : Propagates tab10 := follow short10 go10
lemma prop11 : Propagates tab11 := follow short11 go11
lemma prop20 : Propagates tab20 := follow short20 go20
end DebSokal.Four
