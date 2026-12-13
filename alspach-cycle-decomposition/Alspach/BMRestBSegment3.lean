module

public import Alspach.BMRestBSegment2

@[expose] public section

/-! BM `h = 1` rest: gadget B (`n ≡ 0 mod 6`), the cycle `vB` and the triangles `QB`. -/

namespace Alspach
namespace BMRest

open Finset BMT BMF BMDT BM4 BMH1

variable {n : ℕ} [NeZero n]
set_option maxHeartbeats 3000000 in
theorem vB_inj (hn : 18 ≤ n) (h6 : n % 6 = 0) :
    ∀ i < n, ∀ j < n, vB n i = vB n j → i = j := by
  intro i hi j hj h; unfold vB at h; split_ifs at h <;> first | contradiction | omega


end BMRest
end Alspach
