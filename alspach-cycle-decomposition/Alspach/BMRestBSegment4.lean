module

public import Alspach.BMRestBSegment3

@[expose] public section

/-! BM `h = 1` rest: gadget B (`n ≡ 0 mod 6`), the cycle `vB` and the triangles `QB`. -/

namespace Alspach
namespace BMRest

open Finset BMT BMF BMDT BM4 BMH1

variable {n : ℕ} [NeZero n]
set_option maxHeartbeats 3000000 in
theorem vB_sub (hn : 18 ≤ n) (h6 : n % 6 = 0) :
    ∀ i < n, s(((vB n i : ℕ) : ZMod n), ((vB n ((i + 1) % n) : ℕ) : ZMod n)) ∈
      circulant n (Finset.Icc 1 (n / 2 - 1)) := by
  intro i hi
  rw [succ_mod_eq hi]
  unfold vB
  split_ifs <;> first
    | contradiction
    | exact eI (s := 4) (by omega) (by omega) (by omega)
    | exact eI (s := 2) (by omega) (by omega) (by omega)
    | exact eI (s := 1) (by omega) (by omega) (by omega)
    | exact eI (s := 3) (by omega) (by omega) (by omega)


end BMRest
end Alspach
