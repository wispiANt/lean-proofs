module

public import Alspach.BMRestBSegment1

@[expose] public section

/-! BM `h = 1` rest: gadget B (`n ≡ 0 mod 6`), the cycle `vB` and the triangles `QB`. -/

namespace Alspach
namespace BMRest

open Finset BMT BMF BMDT BM4 BMH1

variable {n : ℕ} [NeZero n]
set_option maxHeartbeats 4000000 in
theorem vB_lt (hn : 18 ≤ n) (h6 : n % 6 = 0) : ∀ i < n, vB n i < n := by
  intro i hi; unfold vB; split_ifs <;> first | contradiction | omega


end BMRest
end Alspach
