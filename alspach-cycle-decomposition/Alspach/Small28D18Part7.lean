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

def raw18Part7 : List (List (List ℕ)) := [
  [[10,0,12],[16,2,4],[13,1,8,0],[1,16,6,10],[10,3,8,2],[16,15,5,9],[15,9,13,8],[15,13,17,11],[1,14,10,17,5],[1,12,16,14,4],[1,11,16,13,6],[1,7,10,15,2],[10,4,11,7,8],[16,0,4,15,7],[15,6,5,8,17],[13,11,3,5,7],[13,3,9,7,14],[7,2,9,17,3],[7,4,17,14,0],[11,12,14,9,0],[9,12,3,6,4],[14,8,6,2,5],[11,8,12,17,2],[6,17,0,2,12],[5,0,3,4,12],[9,1,15,3,16,10,13,5,11,14,6],[12,15,0,6,11,9,10,5,16,8,4,13,2,14,3,1,17,7]]
]
theorem raw18Part7_ok : allOK 18 (by norm_num) raw18Part7 = true := by
  decide +kernel

end Small
end Alspach
