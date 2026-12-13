module

public import Alspach.Small28Check
import all Mathlib.Data.List.Sort

@[expose] public section

/-!
# V Lemma 28 at `n = 18`: 38 computer certificates (found by computer search)

One certificate per canonical list `(3^a, 4^b, 5^c, k, 18)` of V Lemma 28 at `n = 18` (even: the matching {2i, 2i+1} (stdMatch)).
`ok18` checks them all and `fin18` checks that every candidate shape is one of them, both by
`decide +kernel`.
-/

namespace Alspach
namespace Small

def raw18Part3 : List (List (List ℕ)) := [
  [[15,16,10],[15,11,14,6],[15,2,10,7],[16,6,8,2],[16,7,9,15,4],[9,17,15,8,14],[15,13,16,11,5],[16,14,1,6,9],[16,0,14,10,1],[9,4,1,11,2],[9,13,6,4,0],[9,5,13,7,3],[1,13,10,12,5],[1,8,17,4,12],[1,2,17,11,7],[10,8,3,17,6],[6,12,3,5,2],[6,3,11,0,5],[5,7,0,13,17],[5,8,12,17,14],[17,10,4,2,0],[2,7,4,11,12],[4,14,12,0,3],[0,8,13,3,10],[8,7,14,13,11],[9,1,15,3,16,12],[12,15,0,6,11,9,10,5,16,8,4,13,2,14,3,1,17,7]]
]
theorem raw18Part3_ok : allOK 18 (by norm_num) raw18Part3 = true := by
  decide +kernel

end Small
end Alspach
