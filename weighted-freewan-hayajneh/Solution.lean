module

public import FH

public section

/-!
# Proved solution

Comparator checks that each target declaration has exactly the statement of its counterpart in
`Challenge.lean` and uses only the permitted axioms. The targets are the library's own theorems
in `FH.lean`, with the statements of `Challenge.lean` verbatim:

* `FH.freewanHayajneh_eigenSum` (decreasing eigenvalue prefixes, through `FH.kyFan` in
  `FH/KyFan.lean`);
* `FH.freewanHayajneh_kyFan` (Ky Fan norms, through `FH.kyFanNorm_pd` in `FH/Singular.lean`);
* `FH.freewanHayajneh` (unitarily invariant seminorms, through `FH.dominance` in
  `FH/Dominance.lean`).
-/
