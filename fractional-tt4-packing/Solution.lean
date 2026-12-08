module

public import FracTT4

public section

/-!
# Proved solution

Comparator checks that the declarations below have exactly the statements of their
counterparts in `Challenge.lean` and use only the permitted axioms. The proofs are in
`FracTT4.Main`.
-/

namespace FracTT4

open Finset

section Real

open scoped Classical

variable {n : ℕ}

theorem nu4Star_ge (T : Tournament n) :
    (3 / 4 : ℝ) * ((n.choose 2 : ℝ) - turan7 n) ≤ nu4Star T :=
  Main.nu4Star_ge T

theorem nu4Star_ge_exact (hn : n ≤ 16) (T : Tournament n) :
    (n.choose 2 : ℝ) - turan7 n ≤ nu4Star T :=
  Main.nu4Star_ge_exact hn T

theorem nu4Star_exact_attained (hn : n ≤ 16) :
    ∃ T : Tournament n, nu4Star T = (n.choose 2 : ℝ) - turan7 n :=
  Main.nu4Star_exact_attained hn

theorem f_exact (hn : n ≤ 16) : f n = (n.choose 2 : ℝ) - turan7 n :=
  Main.f_exact hn

theorem local8 : Local8 := Main.local8

end Real

end FracTT4
