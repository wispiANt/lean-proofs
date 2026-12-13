module

public import Alspach.BMRestBSegment5

@[expose] public section

/-! BM `h = 1` rest: gadget B (`n ≡ 0 mod 6`), the cycle `vB` and the triangles `QB`. -/

namespace Alspach
namespace BMRest

open Finset BMT BMF BMDT BM4 BMH1

variable {n : ℕ} [NeZero n]
set_option maxHeartbeats 3000000 in
theorem vB_2m (hn : 18 ≤ n) (h6 : n % 6 = 0) :
    s(((n - 1 : ℕ) : ZMod n), ((2 : ℕ) : ZMod n)) ∈ cycleEdges (BM31.hl n (vB n)) :=
  hl_edge' (i := n / 2 - 1) (by omega) (by
    rw [succ_mod_eq (i := n / 2 - 1) (k := n) (by omega)]
    unfold vB cg
    split_ifs <;> first | contradiction | omega)


end BMRest
end Alspach
