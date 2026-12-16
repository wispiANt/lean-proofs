module

public import Duchi

public section

/-!
# Proved solution

The library `Duchi` proves every statement of `Challenge.lean` under the same name, so this
module only imports it. Comparator checks that each declaration has exactly the statement of its
counterpart in `Challenge.lean` and uses only the permitted axioms.

* `Duchi.psd_short`, `Duchi.proj_negative`, `Duchi.projection_classification`,
  `Duchi.psd_negative`: `Duchi/Results.lean`.
* `Duchi.sharp_optimum`: `Duchi/Optimum.lean`.
* `Duchi.projection_iff`, `Duchi.complex_positive`, `Duchi.complex_psd_short`,
  `Duchi.complex_sharp_lower`: `Duchi/Complex.lean`.
* `Duchi.allWords`, `Duchi.distinctWords`: `Duchi/Sampling.lean`.
-/
