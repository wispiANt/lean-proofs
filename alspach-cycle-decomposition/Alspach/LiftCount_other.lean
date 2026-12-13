module

public import Alspach.LiftCount_B

@[expose] public section

namespace Alspach
namespace Dean

open Finset SimpleGraph

section Degree
variable {m : ℕ} [NeZero m] {H1 : Finset (Sym2 (ZMod m))} {x p q : ℕ} [NeZero x]
section Count
variable (h : Hyp m x p q) (hdeg : Deg2 H1 p q) (hW : WPath H1 p q) {j : ℕ} (hj : j < x)
  {k : ℕ} (hk : k < 3)
include h
include hdeg hW hj hk

set_option maxHeartbeats 4000000 in
theorem cnt_other (i : ZMod m) (hC : i ≠ (q : ZMod m)) (hD : i ≠ 0)
    (hE : i ≠ (p : ZMod m)) (hA : i ≠ cA m p q) (hB : i ≠ cB m q) : cnt H1 x p q i j k = 2 := by
  have hd := hdeg i
  unfold cnt
  rw [vcol_other i j hC hD hE hA hB, vcol_other i (j - 1) hC hD hE hA hB, hcolP_gen h j hA hD,
    hPb h j hB hE, hcolQ_gen h j hD hC, hQb h j hC hB]
  first
  | (clear * - hk hj hd; interval_cases k <;> grind (splits := 32))
  | (clear * - hk hj hd; interval_cases k <;> split_ifs at hd ⊢ <;> first | omega | contradiction)
  | (interval_cases k <;> split_ifs at hd ⊢ <;> first | omega | contradiction)


end Count
end Degree

end Dean
end Alspach
