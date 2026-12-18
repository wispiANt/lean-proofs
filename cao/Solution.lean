module

public import Bourin

public section

/-!
# Proved solution

Comparator checks that each target declaration has exactly the statement of its counterpart in
`Challenge.lean` and uses only the permitted axioms. The targets are the library's own theorems,
with the statements of `Challenge.lean` verbatim:

* `Bourin.cao` in `Bourin/Bridge.lean`;
* `Bourin.ky_formula`, `Bourin.ky_trace` in `Bourin/KyFan.lean`;
* `Bourin.bourin` in `Bourin/Bounds.lean`;
* `Bourin.symmetric` (through `Bourin.dominance`) in `Bourin/Dominance.lean`;
* `Bourin.sharp_hermitian` and `Bourin.optimal` in `Bourin/Sharp.lean`.
-/
