module

public import BK

public section

/-!
# Proved solution

Comparator checks that `BK.diameter_three` and `BK.sharpness`, imported here from `BK`, have
exactly the statements of their counterparts in `Challenge.lean` and use only the permitted axioms.
The definitions are in `BK/Base.lean`. The proofs: `BK.threshold_of_range` in `BK.lean` with the
cutoff `BK.cutoff` in `BK/Cutoff.lean`, the upper bound `BK.sufficient` in `BK/Upper.lean` and the
lower bound `BK.sharpness` in `BK/Lower.lean`.
-/
