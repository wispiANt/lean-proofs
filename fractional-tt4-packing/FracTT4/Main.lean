module

public import FracTT4.Recurrence
public import FracTT4.Local8.Final
public import FracTT4.Charged8.Final

@[expose] public section

/-!
# The five Challenge theorems, proved

`Solution.lean` restates each with the exact Challenge statement and applies the one here.
-/

namespace FracTT4.Main

open Finset

theorem local8 : Local8 := FracTT4.L8.local8

theorem nu4Star_ge {n : ℕ} (T : Tournament n) :
    (3 / 4 : ℝ) * ((n.choose 2 : ℝ) - turan7 n) ≤ nu4Star T :=
  nu4Star_ge_of_local8 local8 T

theorem charged8 : FracTT4.Charged8 := FracTT4.C8.charged8

theorem nu4Star_ge_exact {n : ℕ} (hn : n ≤ 16) (T : Tournament n) :
    (n.choose 2 : ℝ) - turan7 n ≤ nu4Star T :=
  nu4Star_ge_exact_of_charged charged8 hn T

theorem nu4Star_exact_attained {n : ℕ} (hn : n ≤ 16) :
    ∃ T : Tournament n, nu4Star T = (n.choose 2 : ℝ) - turan7 n :=
  nu4Star_exact_attained_of_charged charged8 hn

theorem f_exact {n : ℕ} (hn : n ≤ 16) : f n = (n.choose 2 : ℝ) - turan7 n :=
  f_exact_of_charged charged8 hn

end FracTT4.Main
