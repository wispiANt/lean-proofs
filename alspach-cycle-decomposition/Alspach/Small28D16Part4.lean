module

public import Alspach.Small28Check
import all Mathlib.Data.List.Sort

@[expose] public section

/-!
# V Lemma 28 at `n = 16`: 26 computer certificates (found by computer search)

One certificate per canonical list `(3^a, 4^b, 5^c, k, 16)` of V Lemma 28 at `n = 16` (even: the matching {2i, 2i+1} (stdMatch)).
`ok16` checks them all and `fin16` checks that every candidate shape is one of them, both by
`decide +kernel`.
-/

namespace Alspach
namespace Small

def raw16Part4 : List (List (List ℕ)) := [
  [[9,3,1],[1,12,7],[1,10,2,11],[11,6,15,0],[15,4,14,3],[3,13,4,12],[3,0,10,6],[1,6,4,2,13],[1,14,13,0,8],[1,5,11,8,15],[11,4,3,5,14],[11,12,15,5,9],[11,15,13,7,3],[15,7,8,12,2],[4,10,8,2,7],[4,0,12,6,9],[12,9,2,14,10],[2,0,5,13,6],[13,10,5,6,8],[5,8,14,9,7],[9,0,14,7,10],[12,14,6,0,7,11,13,9,15,10,3,8,4,1,2,5]],
  [[13,1,3],[7,8,12],[13,10,1,14],[13,2,7,4],[15,5,6,8],[15,4,14,0],[9,14,10,6],[13,7,1,6,15],[13,5,7,10,8],[7,9,1,11,3],[1,12,4,9,5],[1,15,2,0,8],[15,11,2,9,12],[9,11,6,2,10],[2,12,3,14,8],[8,11,4,0,5],[4,10,12,0,3],[3,6,12,11,5],[5,14,11,0,10],[4,2,14,7,15,3,9,0,13,6],[12,14,6,0,7,11,13,9,15,10,3,8,4,1,2,5]]
]
theorem raw16Part4_ok : allOK 16 (by norm_num) raw16Part4 = true := by
  decide +kernel

end Small
end Alspach
