module

public import Unequal.Main

@[expose] public section

/-! The theorem stated in Challenge.lean. Its definitions are in Unequal/Target.lean. -/

open Finset
namespace Unequal
open EF

theorem unequal_product (r n t : ℕ) (hr : 3 ≤ r) (ht : 1 ≤ t) (hn : t ≤ n)
    (p : Fin r → ℝ) (hp : ∀ i, 0 < p i) (hp' : ∀ i, p i < 1)
    (hc : 5/2 ≤ ∑ i, (1-p i)) : Result p n t := main hr ht hn hp hp' hc

end Unequal
